From Candidate Require Import ProofBatch0093 ProofBatch0051 ProofBatch0089 ProofBatch0023 ProofBatch0120 ProofBatch0034 ProofBatch0014 ProofBatch0001 ProofBatch0032 ProofBatch0000 ProofBatch0024 ProofBatch0039 ProofBatch0052 ProofBatch0067 ProofBatch0007 ProofBatch0065 ProofBatch0002 ProofBatch0013 ProofBatch0040 ProofBatch0047 ProofBatch0072 ProofBatch0086 ProofBatch0011 ProofBatch0003 ProofBatch0080 ProofBatch0054 ProofBatch0085 ProofBatch0090 ProofBatch0063 ProofBatch0055 ProofBatch0025 ProofBatch0006 ProofBatch0069 ProofBatch0096 ProofBatch0094 ProofBatch0060 ProofBatch0057 ProofBatch0078 ProofBatch0012 ProofBatch0059 ProofBatch0062 ProofBatch0100 ProofBatch0035 ProofBatch0038 ProofBatch0073 ProofBatch0053 ProofBatch0046 ProofBatch0082 ProofBatch0097 ProofBatch0098 ProofBatch0005 ProofBatch0026 ProofBatch0083 ProofBatch0081 ProofBatch0102 ProofBatch0019 ProofBatch0095 ProofBatch0044 ProofBatch0021 ProofBatch0077 ProofBatch0074 ProofBatch0075 ProofBatch0010 ProofBatch0045 ProofBatch0076 ProofBatch0058 ProofBatch0066 ProofBatch0004 ProofBatch0022 ProofBatch0043 ProofBatch0091 ProofBatch0084 ProofBatch0092 ProofBatch0036 ProofBatch0056 ProofBatch0018 ProofBatch0107 ProofBatch0106 ProofBatch0108 ProofBatch0101 ProofBatch0070 ProofBatch0071 ProofBatch0088 ProofBatch0087 ProofBatch0099 ProofBatch0009 ProofBatch0049 ProofBatch0028 ProofBatch0116 ProofBatch0103 ProofBatch0111 ProofBatch0113 ProofBatch0119 ProofBatch0104 ProofBatch0105 ProofBatch0037 ProofBatch0042 ProofBatch0029 ProofBatch0068 ProofBatch0064 ProofBatch0117 ProofBatch0118.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From InitE.Guest Require HostMemory Ast GasLimit.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcKd.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbO QbN8 QbTX QbTb QbTG QbTa QbTW QbTZ Qag QOX Qaw Qan QaF Qah Qcr QQ Qac Qai Qci QaWy Q6U QJ QbX Qab QanY Qcv QY QN Qat Qau QG Qar3 QayL QbIB Qae Qar Qad Qct QcJz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yi2C input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys YWo s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yn s hp ->w2n hp<=w2n Yy ->Yb0 s hp ws item ->evaluate(YWo,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists h,Yn t h/\Yb0 t h ws item.
Proof.
intros D start main Sys At U P Work H Limit C Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
destruct(Yh2 YWo s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[exact Ptr|].
refine(YeMR s t hp top ws item C Grow Dom Byte(Yap _ _(proj1 ProofBatch0093.QbTa.ws_frame)(YWo,s)Code(proj2 ProofBatch0093.QbTa.ws_frame)_ _ Run)_).
intros b n a Region Cell.
destruct Work as(Floor&_&_&nib&K&Low).
pose proof(Y7K input ctxt s0 k sys YWo s D Sys At)as Eq.
destruct C as(_&_&_&End&Ready).
assert(Range:w2n ws<=w2n a/\w2n a+8<=w2n hp).
{ unfold YC in Cell;destruct Region as[(-> & ->)|Seg].
- pose proof(proj2(Ydo s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia.
- destruct(Ydo s hp item b n Ready Seg);lia. }
exact(YgGc start s t ret nib hp a lower M(Yac _ _ _ D)Root U P H Limit(eq_trans Eq K)ltac:(lia)ltac:(lia) (proj2 Range)Run Time).
Qed.
Theorem Yi2D input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys Yy0 s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yb0 s hp ws item ->YaI s hp fp sp ->YbA hp fp sp ->Yb6 s Yc1 Yc0 YG ->Y6p s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Yy0,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\Yb0 t top ws next/\Yav owns next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Sep Bounds Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgEz s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yj x)hp);rewrite Frame;exact(proj1 A)).
destruct(Yhye input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(YxI s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgGX _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yj t)h);rewrite Done;exact Hz|exact(conj(YxI z t h ws item Done Cz)Sep)].
- assert(Ae:YZ e).
{ refine(Yli YffR start e YwM lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yac _ _ _ D)U P _(reached_trans _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(YgGX _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Ydo s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yn e h)by(change(Yn(Yj e)h);rewrite Entry;exact Hz).
destruct(YgGW s e y hp fp sp lo hi ws nib empty code_hash item owns out Ms A O Layout Forest(proj1 Work)Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(YxI z e h ws item Entry Cz))))Sep Bounds Call)as(top&next&Hy&Grow&Cy&Away&_).
assert(Hu:Yn u top)by(change(Yn(Yj u)top);rewrite Next;exact Hy).
destruct(Yi2C input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(YxI y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgGX _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yj t)fin);rewrite Exit;exact Hf|exact(conj(YxI last t fin ws next Exit Cf)Away)].
Qed.
Theorem Yi2E input ctxt s0 k sys s t lower hp ws item(owns:word 64->N->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->Yn s hp ->Yb0 s hp ws item ->YgGf s ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\Yb0 t top ws next/\Yav owns next/\ (forall base len a,owns base len ->YC base len a ->w2n YG<=w2n a -> (forall nib,FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n a) ->memory t a=memory s a).
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Sep Bounds Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaI in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(Y7K input ctxt s0 k sys Ycu s D Sys At)as Eq.
destruct(Ydr2 _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yy0,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycu s Yy0 e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgGX _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y6p e ws lo hi).
{ apply(Yco8 s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Yi2D input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item owns v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(YxI s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Sep Bounds Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yj t=Yj z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yj t)top);rewrite Frame;exact Ptr|split;[exact(YxI z t top ws next Frame Ready)|split;[exact Away|]]].
intros base len a Own Cell Floor Low.
rewrite(f_equal(@memory 64 _)Frame:memory t=memory z).
assert(End:lower<=clock(snd(evaluate(Ycu,s))))by(rewrite Run;exact Time).
refine(Yhze input ctxt s0 k sys s e z v nib hp a lower owns D Sys At U P H(proj1(proj2 O)) (eq_trans Eq K)Floor(Low nib(eq_trans Eq K))_(Yhzf input ctxt s0 k sys s hp ws item lower owns D Sys At U P H(proj1(proj2 O))Work WC Sep End)Path Get End).
exists base,len;exact(conj Own(conj Cell(Bounds base len Own))).
Qed.
End QcKd.
Module QcKe.
Import QcKc QcKB QcK0 Qb3 QaC.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q0s QcD Qb9e Qb9Q QbTb Qcj Qag QOX Qaw Qb9F QaF Qah Qg0 QeG QQ Qa9 Qac Qai Q6U Qaq QJ QbX QcK9 QcKd Qcv QY Qbi QN Qat Qau QG Qay Qae Qer Qjo QoA Qhc QbO QoN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition read_segments bs tx msg(tables:list table_instance) (b:word 64)(len:N):= (b=bs/\len=80) \/ (b=tx/\len=72) \/ (b=msg/\len=176) \/exists r,List.In r tables/\YV r b len.
Definition Yi2F bs tx msg kb tables b len:=read_segments bs tx msg tables b len \/ (b=YD bs/\len=64) \/ (b=kb/\len=32).
Theorem Yi2G input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in let tables:=(old++fresh)++warm in let X:=Yi2F bs tx msg kb tables in reached QG.entry_call start Yz sys ->reached Yz sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->w2n ws<=w2n msg ->Yal bs tx ->Yaz s ws item ->YfYw ws item bs -> (forall b len,Yoo ws item b len ->YU b len kb 32) ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (forall r,List.In r tables ->Yav(Yoo ws item)r) ->YgGf s ws ->Yud bs tx msg item ->w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall watch,Yi0M s msg watch ->Yi0M t msg watch) /\ exists next,Yud bs tx msg next/\ (Ych s ws bs ->Ych t ws bs) /\ YbS t ws next kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start tables X Sys At U P Work Low Order(h&Ptr&_&_&Min&WC)Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_&_&_&_&_&Group&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(Y7K input ctxt s0 fuel sys Ycu s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(ReadFit:forall b len,read_segments bs tx msg tables b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]];try solve[lia].
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcI s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Fit:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Order;intros b len[I|[(-> & ->)|(-> & ->)]];[specialize(ReadFit b len I)| |];lia. }
assert(Clear:Yav X item).
{ intros b len c k[I|[(-> & ->)|(-> & ->)]]Seg.
- destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&In&Part)]]].
+destruct(proj1(Loc c k Seg));destruct Order;unfold YU;lia.
+exact(proj1(proj2(Loc c k Seg))).
+exact(proj2(proj2(Loc c k Seg))).
+destruct(Sep r In c k b len(or_intror Seg)Part);[right|left];assumption.
- destruct(Key c k(or_intror Seg));[right|left];assumption.
- destruct(Kb c k(or_intror Seg));[right|left];assumption. }
pose proof WC as(_& (_&Slot) &_&Span0&Ready0).
pose proof(proj2(Ydo s hp item(Yq item)88 Ready0(or_introl(conj eq_refl eq_refl))))as Space0.
assert(Lo:88<=w2n ws)by(change(2701132496<=w2n ws)in Sponge;lia).
set(hold:=fun b len=>X b len \/ (b=ws/\len=w2n(Yq item)-w2n ws) \/ (b=bs/\len=w2n(YD bs)+64-w2n bs)).
assert(Hold:Yav hold item).
{ intros b len c width[Own|[(-> & ->)|(-> & ->)]]Seg.
- exact(Clear b len c width Own Seg).
- left;pose proof(Yt3 s hp item Ready0 c width Seg);lia.
- destruct(proj1(Loc c width Seg));destruct Order;unfold YU;lia. }
assert(Range0:forall b len,hold b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Own|[(-> & ->)|(-> & ->)]];[exact(Fit b len Own)|lia|destruct Order;lia]. }
set(protected:=fun b len=>88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\Yav(Yhzi b len)item).
assert(Extend:forall b len,hold b len ->protected b len).
{ intros b len I;destruct(Range0 b len I)as(L&W&E);refine(conj L(conj W(conj E _))).
intros u m c k(-> & ->)Seg;exact(Hold b len c k I Seg). }
destruct(Yi2E input ctxt s0 fuel sys s t lower hp ws item protected ret D Sys At U P Work H WC Reader(fun b len c k I=>proj2(proj2(proj2 I))b len c k(conj eq_refl eq_refl)) (fun b len I=>conj(proj1 I)(conj(proj1(proj2 I))(proj1(proj2(proj2 I)))))Run Time)as(stop&next&Top&Ready&AllSep&AllKeep).
pose proof(fun b len c k I=>AllSep b len c k(Extend b len I))as Protected.
pose proof(fun b len a I=>AllKeep b len a(Extend b len I))as Keep.
assert(Away:Yav X next)by(intros b len c k I;exact(Protected b len c k(or_introl I))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:YgH s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(Ycu,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yn in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf3Q ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9e.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Ycu,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yh2 Ycu s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yn in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(LayoutKeep:forall a,YiJ bs tx msg tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,read_segments bs tx msg tables b len ->YC b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(ReadFit b len I).
refine(Keep b len a(or_introl(or_introl I))Cell _ _);unfold YC in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[C|[C|[C|(r&b&len&I&Sg&C)]]].
- apply(Frame bs 80 a);[left;auto|exact C].
- apply(Frame tx 72 a);[right;left;auto|exact C].
- apply(Frame msg 176 a);[right;right;left;auto|exact C].
- apply(Frame b len a);[do 3 right;exists r;auto|exact C].
}
split.
{ refine(Yi2A s t bs tx msg fence first ws item next _(ex_intro _ hp(conj H(conj Align(conj Limit(conj Min WC))))) (ex_intro _ stop(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))) (Y1N s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte LayoutKeep)_).
- exists(YS bs pl rows n bo arr tx log builder fence first),hp,old,fresh,warm;exact Lay.
- intros h0 P0 b len L Width End Disj c k d size(-> & ->)Seg.
unfold Yn in P0;rewrite H in P0;injection P0 as<-.
exact(AllSep b len d size(conj L(conj Width(conj End Disj)))Seg). }
exists next;split.
- intros c k Sg;split.
+pose proof(Protected bs(w2n(YD bs)+64-w2n bs)c k(or_intror(or_intror(conj eq_refl eq_refl)))Sg)as Zone.
unfold YU in Zone;destruct Order;lia.
+split.
*apply(Away tx 72 c k);[left;right;left;auto|exact Sg].
*apply(Away msg 176 c k);[left;right;right;left;auto|exact Sg].
- split.
1:{ intros(lo&hi&Minimum&Placed).
exists lo,hi;split;[exact Minimum|].
apply(YrK s t ws bs lo hi _ Placed Slot Span0).
intros a L U0.
refine(Keep ws(w2n(Yq item)-w2n ws)a(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _).
- unfold YC;lia.
- lia.
- intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
split;[exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))|].
split.
+intros b len[Ws|Sg];[apply Key;now left|].
destruct(Away _ _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))Sg);[right|left];assumption.
+split.
*intros b len[Ws|Sg];[apply Kb;now left|].
destruct(Away _ _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))Sg);[right|left];assumption.
*exists stop,old,fresh,warm;split.
-- apply(YrW s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte).
exact LayoutKeep.
-- intros r I c k b len[Ws|Sg]Rw;[apply(Sep r I c k b len);[now left|exact Rw]|].
assert(Z:X b len)by(left;do 3 right;exists r;auto).
destruct(Away b len c k Z Sg);[right|left];assumption.
Qed.
Theorem Yi2H input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in let tables:=(old++fresh)++warm in let X:=Yi2F bs tx msg kb tables in reached QG.entry_call start Yz sys ->reached Yz sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->w2n ws<=w2n msg ->Yal bs tx ->Yaz s ws item ->YfYw ws item bs -> (forall b len,Yoo ws item b len ->YU b len kb 32) ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (forall r,List.In r tables ->Yav(Yoo ws item)r) ->YgGf s ws ->Yud bs tx msg item ->w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yi0H start t msg false.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time.
destruct(Yi2G input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_&next&Gaps&_&Cache).
exists ws,next,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj _(conj Cache Order)))).
intros b len c k(-> & ->)Seg;exact(proj2(proj2(Gaps c k Seg))).
Qed.
End QcKe.
Module QcKf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QEg Qjo QbZl QbTD QbUX QbUe Qh1 QZ QT QU QaF Qao Qkg QdH QQ Qa9 Qac Qaf Qaq QJ QbX Qab QcK8 QcK9 QcK0 QN Qau SiteTracker Qay Qby Qad.
Import QcKa QcJq Qhc Qyu QY QcKb QcKe QaV Qai QG QbhI QbhJ Qer.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi2I {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ych h ws bs ->w2n kb+128<=w2n ws ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->p=Yh guestFn_get_storage_original/\ let c:=set_locals ls(dec_clock x)in Ych c ws bs/\YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Yhe c bs target/\Ya c(strlit "addr")target.
Proof.
intros M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW At Here En.
destruct(YhzI h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache x site args At Here)as(Slab&Cx&Keys&Shape&_).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YN1 x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
split;[reflexivity|].
split.
{ refine(Yhn h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros ptr L H;exact(Slab ptr ltac:(lia)H). }
split;[exact(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)|].
exact(conj(Yio x c bs target eq_refl(Keys target Key))Addr).
Qed.
Definition Yi2J {F}(start h:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first ev kb a b ws cache cm target,w2n ws<=w2n bs/\Ya6 start ws/\ Yud bs tx msg cache/\ Ych h ws bs/\w2n kb+128<=w2n ws/\ Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b/\ FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\YH ev/\ FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\88<=w2n kb/\ Yal bs tx/\ (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) /\ Yr9 ev cm kb/\ Yl h ev 112=Word cm/\Yl h cm 32=Word target/\Yhe h bs target/\ YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Lemma Yi2K {F}(start s t:state 64 F)msg:Yj t=Yj s ->Yi0H start s msg false ->Yi0H start t msg false.
Proof.
intros E(ws&item&kb&bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&W&L&A&C&O).
exists ws,item,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj W(conj L(conj A(conj(YcT s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C)O)))).
Qed.
Theorem Yi2L input ctxt s0 k lower sys h msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->mapped h ->Yi2J start h msg ->forall site x args p ls rt f,lreach(Yh guestFn_op_sstore)h site x ->YN site f args ->QJ.entry_call x f args p ls rt -> (f=strlit "get_storage_original" ->Yi0H start(set_locals ls(dec_clock x))msg true) /\ (f=strlit "get_storage" ->Yi0H start(set_locals ls(dec_clock x))msg false).
Proof.
intros D start Sys VisitH U P Cut M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ev&kb&a&b&ws&cache&cm&target&WS&Work&Loc&Placed&PW&Links&Ev&Fr&Kb&K88&Order&All&Safe&Ptr&Cell&Key&Cache)site x args p ls rt f At Here En.
assert(Lo:w2n bs+80<=w2n msg).
{ pose proof(proj1 Links)as(_&_&_&_&_&_&_&BT&TF&FM&_);lia. }
assert(Low:w2n ws<=w2n msg)by lia.
assert(Sep:Yav(Yhzg msg)cache).
{ intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))). }
assert(Old:forall u site0 args0 body ol ort,lreach(Yh guestFn_op_sstore)h site0 u ->YN site0(strlit "get_storage_original")args0 ->QJ.entry_call u(strlit "get_storage_original")args0 body ol ort ->body=Yh guestFn_get_storage_original/\ let c:=set_locals ol(dec_clock u)in Ych c ws bs/\YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Yhe c bs target/\Ya c(strlit "addr")target).
{ intros u site0 args0 body ol ort;exact(Yi2I h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site0 args0 body ol ort M Links Ev Fr Kb K88 ltac:(lia)Order All Safe Ptr Cell Key Cache Placed PW). }
split;intro Eq;subst f.
- destruct(Old _ _ _ _ _ _ At Here En)as(_&_&C&K&Addr).
exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
refine(conj Work(conj Low(conj Sep(conj C _)))).
exists target;exact(conj K Addr).
- destruct(YNa h x site args At Here)as(_&u&op&ol&ort&value&z&Visit&Called&Enter&Read&E).
refine(Yi2K start z(set_locals ls(dec_clock x))msg ltac:(rewrite E;reflexivity)_).
destruct(Old _ _ _ _ _ _ Visit Called Enter)as(-> &Pc&C&K&Addr).
set(c:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Hit.
destruct(Y19 _ h c z target value Hit(YJ _ _(proj1 M)_ _ Hit)Addr Read)as[Frame|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&B&AtWitness&Run&Exit)].
+exists ws,cache,kb,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj Work(conj Low(conj Sep(conj(YcT c z ws cache kb bs pl rows n bo arr tx log builder msg fence first Frame C)Order)))).
+refine(Yi2K start done_ z msg Exit _).
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb target val(YcT c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry C) (Yio c mark bs target Entry K) (path_mapped _ _ _ _ M AtMark)A Write)as Ck.
destruct(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as(Live&Gap&KB&hp&o&f&w&Lay&Apart).
pose proof(reached_trans _ _ _ _ _ _ VisitH AtWitness)as Path.
pose proof(YaP _ _ _ _ Path)as Time;rewrite Run in Time.
destruct(Yi26 c mark marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first target val C Pc(path_mapped _ _ _ _ M AtMark)Entry A Write Next(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck))as(lo&hi&Minimum&Bound&Forest).
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _(N.le_trans _ _ _ Cut Time)(evaluate_clock _ _ _ _ Run)).
pose proof(Yi28 input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
exact(Yi2H input ctxt s0 k sys before done_ lower ws cache kb bs pl rows n bo arr tx log builder msg fence first hp o f w value D Sys Path U P Work Low Order Live Gap KB Lay Apart Ready Loc WS K88 ltac:(lia)Run(N.le_trans _ _ _ Cut Time)).
Qed.
Definition Yi2M {F}(start:state 64 F)lower(s:state 64 F)ev rec msg:=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->Yi2J start h msg/\ forall site args x body ls rt v z,lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yi0F(set_locals ls(dec_clock x))msg.
Theorem Yi2N input ctxt s0 k lower s ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,s))) ->mapped s ->Yi2M start lower s ev rec msg ->Yi0I start lower s ev rec msg.
Proof.
intros D start Sys U P Cut M Duties h At Frame site f args x body ls rt v z In Lex Here Q En Run Time.
destruct(Duties h At Frame)as(Seed&Write).
destruct(Yi2L input ctxt s0 k lower s h msg D Sys At U P Cut(path_mapped _ _ _ _ M At)Seed site x args body ls rt f Lex Here En)as(Old&Current).
refine(conj Old(conj Current _)).
intro E;subst f;exact(Write site args x body ls rt v z Lex Here Q En Run Time).
Qed.
End QcKf.
Module Qq2.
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
Import alignment.
Import SourceSemantics.
Import alignment.
Import Qf7 Qez Qag Qaw QaF QaW Qah Qdr Qea QlC QaE Qcg Qbg QbCJ QcJk QQ Qdh Qaf QJ QaK QN QG Qay Qby QbCI Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yi2O input ctxt s0 k s bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n Yy ->exists log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ w2n(YD bs)+64<=w2n log/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(Yzz start st M(Yac _ _ _ D)Visit)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
assert(Floor:Ykf(Ylf(w2n log+YP))st).
{ exists stop;split;[exact Pt|unfold Ylf;lia]. }
destruct(YfI1 st _ Cs Floor(YfI5 input ctxt s0 k st D Visit)_ _ From)as(w&W&Bound).
rewrite Ts in W;injection W as<-.
assert(Keep:forall key,Y7O key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yai _ _ All _ _ _ _ Cs Stable From)). }
destruct journal_globals_fixed as[J0 Cap0].
exists log;rewrite(Keep _ J0),(Keep _ Cap0).
refine(conj J(conj Cap(conj Pre(conj _ _)))).
- pose proof(YlH _ Limit);lia.
- destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.
Definition Yi2P(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,Yam s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Theorem Yi2Q input ctxt s0 k s ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yi2P s ev rec ->Yhyr s ev rec.
Proof.
intros D start Site(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&J).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yi2O input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(l&H&Cap&_&Before&After).
rewrite J in H;injection H as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
End Qq2.
Module QcKg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Qb3 QFj QT QaE Qaq QJ Qeh SiteTracker QG.
Import Qas Qa9 Qbb Qay QbVK QbUW QbUu QbUZ QbUa Qck Qao QzL QQ QcKU QN Qby Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition YAx {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:=Yi1Y x bs pl rows n bo arr tx log builder msg fence first kb(snd origin) /\ Yi1a x bs tx msg fence first origin.
Theorem Yi2R {F}(h t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first kb origin lower r site0 x0 args0:let I:=fun x=>YAx x bs pl rows n bo arr tx log builder msg fence first kb origin in mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=scratchStart ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->I x0.
Proof.
intros I M Ev Fr Kb Low Fit Room Order Gap After All Writers Init Run Time At Here.
refine(YgJM h t ev I r lower site0 x0 args0 M Ev Fr _ _ _ Init Run Time At Here).
- intros x y E((Ix&prior&address&lo&items&OK&Rows) &Q).
split.
+split;[exact(Yd1 x y bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(YcX x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ltac:(destruct Order;lia)After E Rows).
+exact(Yi1b x y bs tx msg fence first origin(Ya4 x y bs tx msg fence first E)Q).
- intros x y _(G&D&B&W) (Rows&Q).
exact(Yi1c bs pl rows n bo arr tx log builder msg fence first kb origin x y Low Fit Order Gap After G D B(or_introl W)Rows Q).
- intros site f args x body ls rt v z[Prefix|Other]Lex Call Pre En Body End.
2:{ exact(Writers site f args x body ls rt v z Other Lex Call Pre En Body End). }
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI Lex))Ev)as Ex.
destruct(YH6 h x z ev kb bs site f args body ls rt v M Kb Room ltac:(pose proof(w2n_lt log);lia)Lex Call Prefix En Body Ex(All site x Lex))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yi1c bs pl rows n bo arr tx log builder msg fence first kb origin x z Low Fit Order Gap After Gl D B _(proj1 Pre)(proj2 Pre)).
destruct Eff as[S|W];[left|now right].
intros a EndA;apply S;intro Bad;pose proof(YuF ev a Fr Bad);lia.
Qed.
End QcKg.
Module QcKh.
Import QcKU Qvx Qb3 Qkg QcK8 QcJv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QgR QEg Qyu QbhI QdA QZ QT Qh2 QCP QaF QaG Qzm Qgo Qkg QdD Qiv Qaf Qaq QJ Qab QcKf QcK8 QY QN SiteTracker QG.
Import Qer QcKS QgL QbZl Qan QaE QQ Qao Qad Qac Qm2 Qai QcKT Qba0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yi2S {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Ykn s bs pl rows n bo arr tx log builder msg fence first.
Theorem Yi2T input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->YF s ev ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YlQ s ->YcC bs tx msg fence first s ev ->Yi2S s bs pl rows n bo arr tx log builder msg fence first ->Yi2J start h msg/\ exists kb cm target,YH ev/\FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) /\w2n kb+32<=scratchStart/\ Yr9 ev cm kb/\Yl h ev 112=Word cm/\Yl h cm 32=Word target/\ Yct bs tx msg fence first h target.
Proof.
intros D start Site At E Ev(child&rec&a&b&Fr&Lo&Gap&Stack&L) (bs0&tx0&B&T&Code&Reads)Target Head.
pose proof(proj1 Stack)as Ch;unfold YF in Ev,Ch;rewrite Ev in Ch;injection Ch as<-.
pose proof(proj1 L)as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
assert(Ix:Yd7 s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Reads)).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Low&_&BL&Kb&Fit).
rewrite Bs in BL;injection BL as<-.
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Kb)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&target&Ptr&Cell&Safe&Key).
pose proof(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
split.
2:{ exists kb,cm,target.
refine(conj Fr(conj(proj1 St)_)).
split;[rewrite G;exact Kb|].
split;[change(w2n Yy)with scratchStart in Max;lia|].
split;[exact Safe|].
destruct(YfA bs tx msg fence first s h ev E Target)as(p&value&P&C&KeyAt&_).
unfold Yl in P,C;rewrite Mem in P,C;unfold Yl in Ptr,Cell.
rewrite Ptr in P;injection P as<-;rewrite Cell in C;injection C as<-.
unfold Yl;rewrite Mem;exact(conj Ptr(conj Cell KeyAt)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ev,kb,a,b,ws,cache,cm,target.
refine(conj WS(conj Work(conj Loc(conj(YoP s h ws bs E Placed)(conj PW(conj Lh(conj(proj1 St)(conj Fr _)))))))).
split;[rewrite G;exact Kb|].
change(2701131776<=w2n kb)in Low.
assert(K88:88<=w2n kb)by lia.
refine(conj K88(conj Order _)).
split.
- intros q u Lex.
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Lex))as Visit.
destruct(Yk1 input ctxt s0 k s q u D Site Visit)as(other&Bo&Sk).
assert(C:code s=Yi)by exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Site).
rewrite(Yw5 s u _ C Visit),Bs in Bo;injection Bo as<-;exact Sk.
- split;[exact Safe|].
split;[unfold Yl;rewrite Mem;exact Ptr|].
split;[unfold Yl;rewrite Mem;exact Cell|].
exact(conj(Yio s h bs target E Key)(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)).
Qed.
Definition Yi2U {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=Yi2S s bs pl rows n bo arr tx log builder msg fence first/\ forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->forall site args x body ls rt v z,lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target -> (Ycj h bs tx msg fence first target ->Ycj x bs tx msg fence first target) /\ Yi1Y x bs pl rows n bo arr tx log builder msg fence first kb Gd/\ Ycb h x bs tx msg fence first.
Definition Yi2V {F}(start:state 64 F)lower(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->Yi2J start h msg/\ forall site args x body ls rt v z,lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->qbb s ev rec x ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yi0F(set_locals ls(dec_clock x))msg/\ (forall watch,(forall kb,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Ycb s(set_locals ls(dec_clock x))bs tx msg fence first ->forall prior address lo items,Gd address items ->YbL x bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Yi1S(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb watch) ->YhzO(set_locals ls(dec_clock x))msg watch).
Lemma Yi2W {F}(start:state 64 F)lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):Yi2V start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2M start lower s ev rec msg.
Proof.
intros Both h At E;destruct(Both h At E)as(Read&Write).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
exact(proj1(Write site args x body ls rt v z Lex Here Q En Run Time)).
Qed.
Theorem Yi2X input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YlQ s ->YcC bs tx msg fence first s ev ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->mapped s ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yi2U start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2V start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target U P M Low B L(Seed&Write)h At Frame.
destruct(Yi2T input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first D Site At Frame Ev Warm Core Target Seed)as(Read&kb&cm&target&Fr&Name&Kb&Fit&Safe&Ptr&Cell&Query).
split;[exact Read|].
intros site args x body ls rt v z Lex Here Q En Run Time.
destruct(Write h At Frame site args x body ls rt v z Lex Here Q En Run Time kb cm target Kb Ptr Cell)as(Carry& (Indexes&prior&address&lo&items&OK&Data) &Pass).
assert(Rows:Yi1W x bs pl rows n bo arr tx log builder msg fence first kb).
{ split;[exact Indexes|exists prior,address,lo,items;exact Data]. }
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(proj1(YS0 h x ev cm target kb site args body ls rt Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En))as Body.
assert(Qx:YcG bs target \/Ycj x bs tx msg fence first target).
{ destruct Query as[Old|New];[now left|right;exact(Carry New)]. }
destruct(Yi1X input ctxt s0 k lower h site x args body ls rt bs pl rows n bo arr tx log builder msg fence first target kb D(QY.reached_trans _ _ _ _ _ _ Site At)U P Low B L Lex Here En Body Qx Rows)as(Mode&Ready).
destruct(Yi1U h x ev cm target kb site args body ls rt v z lower bs pl rows n bo arr tx log builder msg fence first Mh Fr Name Kb Fit Safe Ptr Cell Lex Here En Low B L Mode Run Time Ready)as(Ordinary&Packet).
split;[exact Ordinary|intros watch R;apply Packet;refine(R kb Kb _ prior address lo items OK Data)].
refine(Yfc s h _ bs tx msg fence first(Ya4 s h _ _ _ _ _ Frame)_).
exact(Yfc h x _ bs tx msg fence first Pass(Ya4 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl)).
Qed.
End QcKh.
Module QcKi.
Import QcKU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Qbl9 QbSt Qb3 Qbl Qvx QaE Qng Qaki QeG QcKg QN QaT Qae Qad QLN Qaa Qcy QZ QbC Qa0 Qat Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yi2Y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb(origin:Yi1Z F)stop prior address lo items hp old fresh warm:w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yn t stop ->aligned 3 stop ->w2n stop<=w2n Yy -> (forall hp,Yn s hp ->w2n hp<=w2n stop) ->snd origin address items ->YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (forall a,YgD9 bs tx msg log(items++(old++fresh)++warm)a ->memory t a=memory s a) -> (YAx s bs pl rows n bo arr tx log builder msg fence first kb origin ->YAx t bs pl rows n bo arr tx log builder msg fence first kb origin) /\ YfW s t tx msg/\ YbL t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items.
Proof.
intros After D B Names Bs Ts P Al Limit Grow OK Rows Lay Frame.
pose proof(proj1 Lay)as H.
specialize(Grow hp H).
pose proof(YgtG s t stop bs pl rows n bo arr tx prior log kb address builder msg fence first lo hp old fresh warm items Rows Lay After D B Names Bs Ts Frame P Al(conj Grow Limit))as Post.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Frame;left.
destruct A as[X|[X|[X|(r&b&len&I&Sg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
2:{ split;[|exact Post].
pose proof Post as(_& (_&_&_&_&_&Rt&_) &_).
pose proof Lay as(_&_&Max&_&TF&FM&Top&Fit&_&_&_&Tx&_&Group&_).
refine(YgMs s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold Yl;apply Keep;right;right;left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;apply Keep;right;left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya9 s hp hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst q.
apply Keep;do 3 right;exists r,b,len;auto. }
intros((Ix&_) &Q).
split.
- split.
+destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YdeX s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a Lay(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow D B Keep)as(As&Ar).
destruct(YdeX s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b Lay Bin ltac:(change(72+8<=80);lia)Sb Rb Grow D B Keep)as(Bs' &Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs'(conj Br Wb)))].
+exists prior,address,lo,items;split;[exact OK|].
exact Post.
- exact(Yi1b s t bs tx msg fence first origin(Y1N s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay P Al(conj Grow Limit)Bs Ts D B Keep)Q).
Qed.
End QcKi.
Module QcKj.
Import QcKU.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q0s QcD Qb9e Qb9Q QbTb Qcj Qag QOX Qaw Qb9F QaF Qah Qg0 QeG QQ Qac Qai Q6U Qaq QJ QbX QcKd Qcv QY Qbi QN Qat Qau QG Qae Qfg Qan QbSt Qvx QaE Qng QcKe QcKi QcKg QLN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Definition Y6J {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb item(Gd:row_guard) := (forall b len,YV item b len ->YU log YP b len) /\ exists prior address lo inner,Gd address inner/\ YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner/\ forall r,List.In r inner ->Yav(YV item)r.
Definition Yi2Z bs tx msg log tables b len:=read_segments bs tx msg tables b len \/ (b=log/\len=YP).
Theorem Yi2a input ctxt s0 fuel sys s t lower ws item kb(target:Yi1Z HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yaz s ws item ->YgGf s ws -> (exists prior address lo inner hp old fresh warm,snd target address inner/\ YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner/\ Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ Yav(Yi2Z bs tx msg log(inner++(old++fresh)++warm))item) ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (YAx s bs pl rows n bo arr tx log builder msg fence first kb target ->YAx t bs pl rows n bo arr tx log builder msg fence first kb target) /\ YfW s t tx msg/\ (forall next,Yaz t ws next ->Y6J t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(h&Ptr&_&_&Min&WC)Reader(prior&address&lo&inner&hp&old&fresh&warm&OK&Rows&Lay&Clear)Run Time.
set(tables:=inner++(old++fresh)++warm)in*.
set(X:=Yi2Z bs tx msg log tables)in*.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(Y7K input ctxt s0 fuel sys Ycu s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YP)with 16777216;change(YP)with 16777216 in After;lia. }
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcI s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
destruct(Yi2E input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)as(stop&next&Top&Ready&Away&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:YgH s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(Ycu,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yn in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf3Q ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9e.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Ycu,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yh2 Ycu s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yn in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold Yf3Q;cbn[List.In];tauto. }
assert(Cells:forall a,YgD9 bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YC b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YC in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[[C|[C|[C|(r&b&len&I&Sg&C)]]]|C].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+apply(Frame log YP a);[right;auto|exact C].
}
destruct(Yi2Y s t bs pl rows n bo arr tx log builder msg fence first kb target stop prior address lo inner hp old fresh warm After Dom Byte Counters Bs Ts Top Al(proj2 Span)ltac:(intros h0 P0;unfold Yn in P0;rewrite H in P0;injection P0 as<-;exact(proj1 Span))OK Rows Lay Cells)as(Post&Records&RowsT).
split;[exact Post|split;[exact Records|]].
intros q Live.
assert(LiveNext:Yaz t ws next)by(exists stop;exact(conj Top(conj Al(conj(proj2 Span)(conj Min Ready))))).
pose proof(proj2(live_cache_unique t ws next ws q LiveNext Live))as ->.
split.
- intros b len Seg;exact(Away log YP b len(or_intror(conj eq_refl eq_refl))Seg).
- exists prior,address,lo,inner;split;[exact OK|split;[exact RowsT|]].
intros r I c k b len Seg Part.
assert(Own:X b len).
{ left;do 3 right;exists r;split;[apply in_or_app;now left|exact Part]. }
destruct(Away b len c k Own Seg);[right|left];assumption.
Qed.
End QcKj.
Module QcKk.
Import QcKU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QEg Qjo QbNk QNq QbhL QbUW QbZx QbUZ QbUa QFj QbNg QbNp QT Qa2 QxH Qw5 Qvx Qao QgY QaE QdP QdH QQ Qa9 Qac Qaq Qab QcKj QcJq QN SiteTracker Qay Qby Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yi2b {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(Gd:row_guard):mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Y6J h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->forall x site args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->Y6J(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb cache Gd.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After(Log&prior&address&lo&items&OK&Rows&Sep)x site args ls Lex Here.
split;[exact Log|exists prior,address,lo,items;split;[exact OK|split;[|exact Sep]]].
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\ YbL u bs pl rows n bo arr tx prior log kb address builder msg fence first lo items).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z E(Name&R);split.
- rewrite(f_equal(@globals 64 _)E:globals z=globals u);exact Name.
- exact(YcX u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E R). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Whole:YlE opcode h P YYH).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yj u)u eq_refl Pre)as(E&Ru).
apply(Move z(Yj z)eq_refl).
unfold YYH in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(YH6 h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[now rewrite G|].
destruct Eff as[S|[Early|Key]].
+refine(YzC u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After(conj G(conj D(conj B _)))Ru).
intros ptr H;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);change scratchStart with(w2n Yy)in H;lia.
+exact(Y7M u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items kb Low ltac:(lia)Before After G D B Early Ru).
+exact(YD0 u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items(proj1 Order)Gap After G D B Key Ru).
- apply bool_decide_spec in Warm;subst f.
destruct(proj1(YhzH h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)u q argv Visit Call)as(_&Cu&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Visit))as Mu.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mu)En Yw2)as ->.
set(en:=set_locals ls0(dec_clock u))in*.
split;[exact(eq_trans(YbN(strlit "ev")_(YbK _ 8)_ ProofBatch0096.QbZx.warm_ev en z _(proj1 Mu)Run)E)|].
destruct(proj1(Ygm2 en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb Mu Fr E(All q u Visit) (Yi2 u en fl ev c d eq_refl Car)L Order(YcT u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Run))as(e&t&top&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&Exit).
pose proof(YD0 u e bs pl rows n bo arr tx prior log kb address builder msg fence first lo items(proj1 Order)Gap After G D B W Ru)as Re.
exact(YcX t z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After Exit(Yfwj e t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items d top(YD bs) (n2w 1)rv Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
destruct(YgIF h x P site args(proj1 M)(Move h(Yj h)eq_refl(conj Ev Rows))Whole Lex Here)as(End&_).
exact(proj2(Move(Yj x) (set_locals ls(dec_clock x))eq_refl End)).
Qed.
End QcKk.
Module QcKl.
Import QcKU.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QcD Qjo QbTb QaF QaE Qa9 Qai Q6U QJ QbX QcKj Qer QcKg QN Qat Qau QG QLN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yi2c input ctxt s0 fuel sys s t lower ws item kb(target:Yi1Z HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yud bs tx msg item ->YgGf s ws ->Yal bs tx ->Y6J s bs pl rows n bo arr tx log builder msg fence first kb item(snd target) ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (YAx s bs pl rows n bo arr tx log builder msg fence first kb target ->YAx t bs pl rows n bo arr tx log builder msg fence first kb target) /\ YfW s t tx msg/\ (forall next,Yaz t ws next ->Y6J t bs pl rows n bo arr tx log builder msg fence first kb next(snd target)).
Proof.
intros D start Sys At U P Work WS Before After(Live&_&_&hp&old&fresh&warm&Lay&Sep)Loc Reader Order(Log&prior&address&lo&inner&OK&Rows&Inner)Run Time.
refine(Yi2a input ctxt s0 fuel sys s t lower ws item kb target bs pl rows n bo arr tx log builder msg fence first ret D Sys At U P Work WS Before After Live Reader _ Run Time).
exists prior,address,lo,inner,hp,old,fresh,warm;split;[exact OK|]. refine(conj Rows(conj Lay _)).
intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YU;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- apply in_app_or in I;destruct I as[In|In].
+exact(YCN item r(Inner r In)b len c k Sg Seg).
+destruct(Sep r In c k b len(or_intror Seg)Sg);[right|left];assumption.
- exact(Log c k Seg).
Qed.
End QcKl.
Module QcKm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Qb3 QT QaE QJ SiteTracker.
Import Qas Qbb Qao QQ QcKU QN Qab QU QaC QbUb Qau QaT Qg7 Qkf QcKg QbhO QbhZ QbhI QajF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem setter_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin addr rv:mapped s ->w2n log+YP<=w2n tx ->Yhe s bs addr ->YAx s bs pl rows n bo arr tx log builder msg fence first kb origin ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->YAx t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Ready((Ix&prior&address&lo&inner&OK&Rows) &Q)Arg Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(conj(Ydbf s t bs pl rows n bo arr tx log builder msg fence first rv Tables(proj1 Ix)M Run) (Ygms s t bs pl rows n bo arr tx log builder msg fence first addr rv Tables Ready M Arg Run)).
+exists prior,address,lo,inner;split;[exact OK|].
exact(proj2(YgmI s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner addr rv M After Ready Rows Arg Run)).
- refine(Yi1b s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X Tables RX)as Joined.
apply(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YgmH s t bs tx msg fence first addr rv O M Ready Arg Run Joined BsR TxR MsgR)).
Qed.
End QcKm.
Module QcKn.
Import QcKU QcKc QcKB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QEg Qjo QbTD QT QU QaF Qao QQ Qa9 Qac Q6U Qaf QJ QbX Qab QcK8 QN Qau SiteTracker.
Import QcKa Qhc Qyu QcKb QcKe QaV Qah Qai QG QbhI QbhJ Qer QcKm QcKl QbhO QcKg QFj Qb3 QgL Qeh QaE QLN QbYL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbO4 QbFM.
Import QcKj QaK.
Definition Yi2d {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):=Ych x ws bs/\exists next,YbS x ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yud bs tx msg next/\ Y6J x bs pl rows n bo arr tx log builder msg fence first kb next Gd.
Lemma Yi2e {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb ws(Gd:row_guard):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj y=Yj x ->Yi2d x bs pl rows n bo arr tx log builder msg fence first kb ws Gd ->Yi2d y bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros B L E(Placed&next&C&Loc&Log&prior&address&low&inner&OK&Rows&Sep).
split;[exact(YoP x y ws bs E Placed)|].
exists next;refine(conj(YcT x y ws next kb bs pl rows n bo arr tx log builder msg fence first E C)(conj Loc(conj Log _))).
exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]].
exact(YcX x y bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L E Rows).
Qed.
Theorem Yi2f input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let I:=fun x=>YAx x bs pl rows n bo arr tx log builder msg fence first kb origin in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych c ws bs ->Yud bs tx msg item ->Yal bs tx ->Yhe c bs addr ->Ya c(strlit "addr")addr ->Y6J c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) -> (body=Yh guestFn_get_storage_original \/body=YCE) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) -> (I c ->I t) /\YfW c t tx msg/\ (88<=w2n kb ->w2n kb+32<=w2n bs -> (forall watch,Yi0M c msg watch ->Yi0M t msg watch) /\ Yi2d t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)).
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yj y=Yj x ->I x ->I y).
{ intros x y E((Ix&prior&address&lo&inner&OK&Rows) &Q).
split.
- split;[exact(Yd1 x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(YcX x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(Yi1b x y bs tx msg fence first origin(Ya4 x y bs tx msg fence first E)Q). }
assert(PathCases:Yj t=Yj c \/exists en fin before last rv,reached Yz sys(Yh guestFn_record_pre_state_read)en/\Yj en=Yj c/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached Yz sys Ycu before/\evaluate(Ycu,before)=(Some(panSem.Return v),last) /\Yj t=Yj last).
{ destruct Choice as[->| ->].
- exact(Y19 _ sys c t addr v At(YJ _ _(proj1 Ms)_ _ At)Addr Run).
- exact(Yfxz _ sys c t addr v At(YJ _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- split;[exact(Frame c t E)|split;[exact(YgV c t tx msg E)|]].
intros _ _;split;[exact(Yi29 c t msg E)|]. apply(Yi2e c t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L E).
split;[exact Placed|exists item;exact(conj Cache(conj Loc Clear))].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(Yio c mark bs addr Entry Key)as Rk.
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi26 c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaP _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi28 input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(ClearB:Y6J before bs pl rows n bo arr tx log builder msg fence first kb item(snd origin)).
{
destruct Clear as(Log&prior&address&low&inner&OK&Rows&Sep).
split;[exact Log|exists prior,address,low,inner;split;[exact OK|split;[|exact Sep]]].
apply(YcX marked before bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Next).
exact(proj2(YgmI mark marked bs pl rows n bo arr tx log builder msg fence first prior kb address low inner addr val Mm L Rk(YcX c mark bs pl rows n bo arr tx prior log kb address builder msg fence first low inner B L Entry Rows)A Write)).
}
destruct(Yi2c input ctxt s0 k sys before done_ lower ws item kb origin bs pl rows n bo arr tx log builder msg fence first v D Sys Path U P Work WS B L Cb Loc Ready Order ClearB Read Time)as(Advance&Records&Sep).
split.
+intro Init;apply(Frame done_ t Exit);apply Advance;apply(Frame marked before Next).
exact(setter_mark mark marked bs pl rows n bo arr tx log builder msg fence first kb origin addr val Mm L Rk(Frame c mark Entry Init)A Write).
+split.
1:{ refine(Yho c mark t tx msg(YgV c mark tx msg Entry)_).
refine(Yho mark marked t tx msg(YgQ6 mark marked bs pl rows n bo arr tx log builder msg fence first val _ _ Mm Write)_).
- destruct(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0.
- destruct Ck as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0.
- exact(Yho marked before t tx msg(YgV marked before tx msg Next) (Yho before done_ t tx msg Records(YgV done_ t tx msg Exit))). }
intros K88 KB.
destruct Cb as(Live&Gap&KB0&hp&o&f&w&Lay&Apart).
pose proof Lay as(_&_&_&BT&TF&FM&MF&_).
destruct(Yi2G input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp o f w v D Sys Path U P Work ltac:(lia)Order Live Gap KB0 Lay Apart Ready Loc WS K88 KB Read Time)as(Through&next&Gaps&Place&Prefix).
split.
{ intros watch W.
refine(Yi29 done_ t msg Exit watch(Through watch(Yi29 marked before msg Next watch _))).
exact(Yi2B mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val Mm Rk A Write(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Ck watch(Yi29 c mark msg Entry watch W)). }
apply(Yi2e done_ t bs pl rows n bo arr tx log builder msg fence first kb ws(snd origin)B L Exit).
split;[apply Place|exists next;exact(conj Prefix(conj Gaps(Sep next(proj1 Prefix))))].
apply(Yhn c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yam mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0. }
pose proof(Yi25 mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
Qed.
Theorem Yi2g input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let I:=fun x=>YAx x bs pl rows n bo arr tx log builder msg fence first kb origin in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych c ws bs ->Yud bs tx msg item ->Yal bs tx ->Yhe c bs addr ->Ya c(strlit "addr")addr ->I c ->Y6J c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) -> (body=Yh guestFn_get_storage_original \/body=YCE) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Choice Run Cut.
exact(proj1(Yi2f input ctxt s0 k lower sys body c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Clear Choice Run Cut)Init).
Qed.
Theorem Yi2h input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let I:=fun x=>YAx x bs pl rows n bo arr tx log builder msg fence first kb origin in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_storage_original)c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych c ws bs ->Yud bs tx msg item ->Yal bs tx ->Yhe c bs addr ->Ya c(strlit "addr")addr ->I c ->Y6J c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->evaluate(Yh guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear.
exact(Yi2g input ctxt s0 k lower sys(Yh guestFn_get_storage_original)c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v D Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear(or_introl eq_refl)).
Qed.
End QcKn.
Module QcKo.
Import Base Classical.
Import words.
Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeF QbNG QbNH QbNI QZ QU QQ Qa9 Qab Qcy QaQ QN Qat Qau Qay QKR QaT Qae QbC Qkh Qa0 QcN Q7z QbNz Qjo QEg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yi2i {F}(s t:state 64 F)bs tx msg fence first(O:word 64->N->Prop):O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first O ->O(YD bs)64 ->Ygy s tx(Build_record_table 24 52 56 32) ->Yal bs tx ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 24 "k",s)=(None,t) ->Y7 t bs tx msg fence first O/\ (forall b len a,O b len ->YC b len a ->memory t a=memory s a) /\ (forall ws cache kb pl rows n bo arr log builder,YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbS t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros BsR TxR MsgR M Tables Buffer(h&q&P&Q&R)Order K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_&Group&_&Bounds).
destruct(Ybq s tx _ _ spec Tx Member)as(pre&item&post&Parts&Slot&Width&_).
set(tab:=Yq item).
set(key:=YD bs).
destruct(Yl4 s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:Yfve en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
assert(Query:mark_key en tab key).
{
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(Yl s tx 24=Word(Yq item))in Read.
change(Yl s tx 24=Word(Yq q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(Ya9 s h hp q item(proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists hp,item;split;[change(Yn(Yj en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(YiL s en hp item Entry R)|]].
right;unfold key.
refine(YecI hp item(YD bs)8 _ _ _ _).
- apply aligned_align.
- rewrite Width;change(record_key_size spec)with 52;lia.
- exact(proj2(proj2(Bounds _ _ Buffer))).
- intros base len ptr width(-> & ->)Seg;exact(proj2(proj1 Group item In)_ _ _ _ Buffer Seg). }
destruct(Yfvg en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YvF s en bs tx msg fence first O Entry Tables)Mark(Yfva _ _ _ _ Query)T Key V Body)as(Final&Protected&_).
pose proof(YvF fin t bs tx msg fence first O Exit Final)as Own.
split;[exact Own|].
split.
2:{ intros ws0 cache kb pl rows n bo arr log builder Prefix.
apply(YcT fin t ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(Yfx2 en fin ws0 cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcT s en ws0 cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark(Yfva _ _ _ _ Query)Me T Key V Body). }
intros b len a U C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Protected b len a U C).
Qed.
End QcKo.
Module QcKp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QeF QaC Qb9A Qb9P Qb9E QbNy QU Qu3 Qv8 Qvx QaE QQ Qa9 QcKo Qb8c QN Qat Qau Qay QaT QbAC Qkh Qa0 QhV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi2j {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kbuf address lo L:let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yal bs tx ->Ygy s tx(Build_record_table 24 52 56 32) ->R s ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 24 "k",s)=(None,t) ->R t.
Proof.
intros R M After Order Links Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf2C s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YHp(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
set(key:=YD bs).
destruct(Yi2i s t bs tx msg fence first O BsR TxR MsgR M Tables(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order K Run)as(Own&Keep&_).
destruct(Yf6U(Yec 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf3H s t bs tx msg fence first O hp spec "k" key Tables Member M K Run(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YC b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf2D s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydf s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Ydf t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf2V s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf0W t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(Yfx0 s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QcKp.
Module QcKq.
Import QcKU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QeF QaC Qb3 QbUc QU QaE QQ Qa9 QcKg QcKo QcKp Qkf QN Qay QaT Qkh QhV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi2k {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin:mapped s ->w2n log+YP<=w2n tx ->Yal bs tx ->Ygy s tx(Build_record_table 24 52 56 32) ->YAx s bs pl rows n bo arr tx log builder msg fence first kb origin ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 24 "k",s)=(None,t) ->YAx t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After Order Links((Ix&prior&address&lo&inner&OK&Rows) &Q)Arg Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(YgIO s t bs pl rows n bo arr tx log builder msg fence first(YD bs)Tables Ix M Arg Run).
+exists prior,address,lo,inner;split;[exact OK|].
exact(Yi2j s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo inner M After Order Links Rows Arg Run).
- refine(Yi1b s t bs tx msg fence first origin _ Q).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X Tables RX)as Joined.
apply(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Yi2i s t bs tx msg fence first O BsR TxR MsgR M Joined(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder)))Links Order Arg Run)).
Qed.
End QcKq.
Module QcKr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QbNs QEg Qjo Qhc QbZm Qyu QbhI QbNg QbFM Qro QbFK QT QEr QU Qbe Qec FirstDirectRows Qw5 QgY QaE QQ Qa9 Qbb Qab QcKg QcKU QcKo QcKp QcKq QN Qat SiteTracker Qay Qby QH0 QaT QaA.
Import QcKj QhV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem Yi2l {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb target:let I:=fun x=>YAx x bs pl rows n bo arr tx log builder msg fence first kb target in let Clear:=fun x=>Y6J x bs pl rows n bo arr tx log builder msg fence first kb cache(snd target)in 88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->I c ->Clear c ->88<=w2n ws ->Ych c ws bs ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Ygm c tx ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ya mid(strlit "addr")addr/\Yhe mid bs addr/\ YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Ych mid ws bs/\I mid/\Clear mid.
Proof.
intros I Clear Low Room Gap After Init SepRows WS Place M Addr Sk Order Links Cache Key Run.
pose proof(proj1 Init)as(_&old&base&lo&inner&_& (_& (_&_&_&_&_&Rc0&_) &_)).
pose proof(proj1 M)as C.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCg)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(Yglw c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
split;[exact(Ygly x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs)Rx(Yio z1 x1 bs addr eq_refl Kz)Mx(YaT _ _ _)Mark)|].
pose proof(YgTW c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(Yi2i x1 mid bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaT _ _ _)Mark)as(_&Hold&Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:YdV c x1(w2n(YD bs))52)by exact U1.
split.
+refine(Yhn c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
*apply Buf;left;destruct Order;lia.
+split.
*refine(Yi2k x1 mid bs pl rows n bo arr tx log builder msg fence first kb target Mx After Order(proj1 Lx)_(YaT _ _ _)Mark).
exact(Yi1c bs pl rows n bo arr tx log builder msg fence first kb target c x1 Low Room Order Gap After G1 D1 B1(or_intror(or_intror Buf)) (proj1 Init)(proj2 Init)).
*destruct SepRows as(Log&prior&address&floor&items&OK&Rows&Sep).
split;[exact Log|exists prior,address,floor,items;split;[exact OK|split;[|exact Sep]]].
exact(Yi2j x1 mid bs pl rows n bo arr tx log builder msg fence first prior kb address floor items Mx After Order(proj1 Lx) (YD0 c x1 bs pl rows n bo arr tx prior log kb address builder msg fence first floor items(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaT _ _ _)Mark).
Qed.
End QcKr.
Module QcKs.
Import QcKU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Qjo QgL Qhc QbhI Qb3 QFj QbFM Qro QU QaF Qah QaE QQ Qa9 Qac Qai QJ QbX Qeh Qab Qer QcKn QcKg QcKr QY QN SiteTracker QG Qay Qby.
Import QcKj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi2m input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let I:=fun x=>YAx x bs pl rows n bo arr tx log builder msg fence first kb origin in reached QG.entry_call start Yz sys ->reached Yz sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych c ws bs ->Yud bs tx msg item ->Yal bs tx ->Yhe c bs addr ->Ya c(strlit "addr")addr ->I c ->Y6J c bs pl rows n bo arr tx log builder msg fence first kb item(snd origin) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YD bs)+64<=w2n log ->88<=w2n ws ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Ygm c tx ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->I t.
Proof.
intros D start I Sys At U P Work WS B L Cache Placed Loc Order Key Addr Init Clear Low Room Gap Min Sk Links Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(Frame:forall x y,Yj y=Yj x ->I x ->I y).
{ intros x y E((Ix&prior&address&lo&inner&OK&Rows) &Q).
split.
- split;[exact(Yd1 x y bs tx E Ix)|].
exists prior,address,lo,inner;split;[exact OK|].
exact(YcX x y bs pl rows n bo arr tx prior log kb address builder msg fence first lo inner B L E Rows).
- exact(Yi1b x y bs tx msg fence first origin(Ya4 x y bs tx msg fence first E)Q). }
destruct(Yi2l c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb origin Low Room Gap L Init Clear Min Placed(path_mapped _ _ _ _ Ms At)Addr Sk Order Links Cache Key Run)as(mid&last&Visit&End&Close&A&Readable&Cm&Pm&Im&Sep).
apply(Frame last t Close).
exact(Yi2g input ctxt s0 k lower sys YCE mid last bs pl rows n bo arr tx log builder msg fence first kb origin addr ws item v D Sys(QY.reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Visit))U P Work WS B L Cm Pm Loc Order Readable A Im Sep(or_intror eq_refl)End Cut).
Qed.
End QcKs.
Module QcKt.
Import QcKU QcKc QcKB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Qjo Qhc QbhI QdA QZ QT QaF Qgo Qaq QJ QbX Qab QcKf QcK8 QY QN SiteTracker QG.
Import Qer QgL QbZl QaE QQ Qao Qad Qai Qba0 Qby Qay QcKg QcJq QLN Qro.
Open Scope N_scope.
Import QU QbFM Qro QcKn QcKj QcKU Qh1 QjI QbZE QbNK Qcy Qau QbUX QdH Qa9 QbZl QbUW.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma Yi2n {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb dispatchOrigin target(Gd:row_guard):YAx s bs pl rows n bo arr tx log builder msg fence first kb(dispatchOrigin,target,Gd) ->Yhe s bs target.
Proof.
intros((Reads&prior&address&lo&inner&_& (_& (_&_&_&_&_&Tables&_) &_)) &_&Key).
destruct Key as[Sep|Created].
+assert(Q:Yem s bs tx target).
{ destruct Sep as[Before|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Reads Before)|now left]. }
pose proof Tables as(hp&_&_&_&H&Al&_).
destruct(Yfvm s bs target hp H Al(proj2(Ygr s bs tx target Reads Q)))as(tab&Slot&h&r&Ph&Addr&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Ya9 s h h0 r r0(proj1 Row)(proj1 Row0));pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
+destruct(proj2(YlY s bs tx msg fence first target Created Reads))as(h&r&H&Slot&Row&Size&Q).
exists h,r;exact(conj H(conj Slot(conj Row(conj Size(or_intror Q))))).
Qed.
Theorem Yi2o input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys opcode h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya6 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yud bs tx msg cache ->mapped h ->Ygm h tx ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ych h ws bs ->w2n kb+128<=w2n ws -> (forall u p ol ort v z,lreach opcode h YpQ u ->QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v),z) ->Y6J(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd) ->lreach opcode h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->body=YfV/\ Ya(set_locals ls(dec_clock x))(strlit "addr")target/\ Ygm(set_locals ls(dec_clock x))tx/\ (forall watch,(forall u ol,lreach opcode h YpQ u ->Yi0M(set_locals ol(dec_clock u))msg watch) ->Yi0M(set_locals ls(dec_clock x))msg watch) /\ Yi2d(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Clear Lex Call En.
destruct(YNa h x site args Lex Call)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIG x target args body ls rt(Ydb _ _ _ _(proj1 M)Lex)Tx Call En)as(-> &Ax).
split;[reflexivity|split;[exact Ax|]].
assert(E:Yj(set_locals ls(dec_clock x))=Yj z)by(rewrite Resume;reflexivity).
destruct(YhzI h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 KB Order All Cache u YpQ read_args Visit Called)as(_&_&_&_&Earlier).
destruct(Yi2I h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target YpQ read_args op ol ort M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> &Pc&C&K&Addr).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Hit.
destruct(proj2(Yi2f input ctxt s0 k lower sys(Yh guestFn_get_storage_original) (set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value D Sys(QY.reached_trans _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Addr(Clear u _ ol ort value z Visit Enter Read) (or_introl eq_refl)Read Cut))as(OriginalRecords&Cached).
split.
- exact(proj2(YgV z(set_locals ls(dec_clock x))tx msg E) (proj2 OriginalRecords(proj2(YgV u(set_locals ol(dec_clock u))tx msg eq_refl)(proj2 Earlier HeadLinks)))).
- destruct(Cached K88 ltac:(lia))as(Move&After).
split;[|exact(Yi2e z(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first kb ws Gd B L E After)].
intros watch Before;exact(Yi29 z _ msg E watch(Move watch(Before u ol Visit))).
Qed.
End QcKt.
Module QcKu.
Import QcKU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QgR QdA QZ QT Qh2 QCP QaF QaG Qzm Qiv Qaq QJ Qab QcK8 QY QN SiteTracker QG.
Import QgL QQ Qao Qac Qba0 Qq2 Qby Qay QbVG QFj QcKg QcKh Qeh Qvx QaV Qzy.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition Yi2p {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=exists prior old address lo items,Gd address items/\YbL s bs pl rows n bo arr tx prior log old address builder msg fence first lo items.
Definition Yi2q {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=forall h,reached Yz s opcode h ->Yj h=Yj s ->forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->let I:=fun x:state 64 F=>YAx x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z.
Theorem Yi2r input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YlQ s ->YcC bs tx msg fence first s ev ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->lower<=clock(snd(evaluate(Yz,s))) ->Yi2S s bs pl rows n bo arr tx log builder msg fence first ->Yi2p s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2q s lower ev bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2U start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core Target M Journal Time Head(prior&old&address&lo&items&OK&Rows)Calls.
split;[exact Head|].
intros h At E site args x body ls rt v z Lex Here _ _ _ _ kb cm target Kb Ptr Cell.
destruct(Yi2T input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first D Site At E Ev Warm Core Target Head)as(_&key&ptr&addr&Fr&Name&Key&Fit&_&P&C&Query).
rewrite Kb in Key;injection Key as<-;rewrite Ptr in P;injection P as<-;rewrite Cell in C;injection C as<-.
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&w&_&_&Max&BT&TF&FM&MF&FH&Bs&Ts&_) &_) &_).
destruct Core as(bs0&tx0&B&T&_&Reads).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
destruct(Yi2O input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&Gap&Before&After).
rewrite Journal in J;injection J as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yh8 input ctxt s0 k s D Site)as(block&buf&Low&_&BL&Buf&Room).
rewrite Bs in BL;injection BL as<-.
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord buf))in Buf.
rewrite(f_equal(@globals _ _)E:globals h=globals s)in Kb;rewrite Kb in Buf;injection Buf as<-.
assert(Init:YAx h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)).
{ refine(conj(conj(Yd1 s h bs tx E Reads)_) (conj(fun X R=>R)Query)).
exists prior,address,lo,items;split;[exact OK|].
exact(YcX s h bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E(YDb s bs pl rows n bo arr tx prior log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u L.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ L))as Hit.
destruct(Yk1 input ctxt s0 k s q u D Site Hit)as(b&Hb&Sk).
rewrite(Yw5 s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
assert(Key:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
pose proof(YaP _ _ _ _ At)as Cut.
destruct(evaluate(opcode,h))as[r t]eqn:Run.
change(2701131776<=w2n kb)in Low.
destruct(Yi2R h t ev bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)lower r site x args(path_mapped _ _ _ _ M At)Name Fr Key ltac:(lia)Room Fit Order Gap After All(Calls h At E kb cm target Key Ptr Cell)Init Run(N.le_trans _ _ _ Time Cut)Lex Here)as(Ready&Pass&Mode).
split;[|exact(conj Ready Pass)].
intro New;destruct Mode as[Bad|Good];[|exact Good].
exfalso;exact(YgU8 h bs tx msg fence first target New Bad).
Qed.
End QcKu.
Module QcKv.
Import QcKU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QaC Qb3 QbUb QbNp QbNn QZ QT QU QaE QQ QcKg Qkf QN Qau Qae QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yi2s {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb origin r hp key value ret:mapped s ->w2n log+YP<=w2n tx ->YAx s bs pl rows n bo arr tx log builder msg fence first kb origin ->Yl s msg 160=Word(Yq r) ->YaR s hp r ->Yn s hp ->Yfwe r hp key ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YAx t bs pl rows n bo arr tx log builder msg fence first kb origin.
Proof.
intros M After((Ix&prior&address&lo&items&OK&Rows) &Mode)Slot Tr H Q T K V Run.
pose proof Rows as(_& (_&_&_&_&_&Tables&_) &_).
split.
- split.
+exact(YgIM s t bs pl rows n bo arr tx log builder msg fence first _ _ _ ret Tables Ix(or_intror Slot)M T K V Run).
+exists prior,address,lo,items;split;[exact OK|].
exact(Yfwj s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items r hp key value ret M After Rows(or_intror Slot)Tr H Q T K V Run).
- refine(Yi1b s t bs tx msg fence first origin _ Mode).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X Tables RX)as Joined.
apply(Yd3 t bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(Yfwf s t bs tx msg fence first r hp key value ret Ow BsR TxR MsgR M Joined(or_intror Slot)Tr H Q T K V Run)).
Qed.
End QcKv.
Module QcKw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QT QaE Qaq QJ SiteTracker QG.
Import Qas Qa9 Qbb Qay QbVK QbUW QbUu QbUZ Qao QQ QcKU QN Qby Qab Qac QbUb Qau QaT Qg7 Qkf QcKg Qjo QbhL Qjm Qb0 QcKv QEg QxH QdH QcJq Qw5 QgY QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yi2t {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb target:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YAx c bs pl rows n bo arr tx log builder msg fence first kb target ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YAx t bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Fit Gap After(Rows&Mode)Run.
destruct(proj1(Ygm2 c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb M Fr Ev Sk Car Links Order Prefix Run))as(e&u&hp&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&E).
pose proof(Yi1c bs pl rows n bo arr tx log builder msg fence first kb target c e Low Fit Order Gap After G D B(or_intror(or_intror W))Rows Mode)as Pre.
destruct(Yi2s e u bs pl rows n bo arr tx log builder msg fence first kb target b hp(YD bs) (n2w 1)rv Me After Pre Slot Tr H(or_intror Q)T K V Body)as(Ru&Qu).
refine(Yi1c bs pl rows n bo arr tx log builder msg fence first kb target u t Low Fit Order Gap After(f_equal(@globals _ _)E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)_ Ru Qu).
left;intros ptr _;rewrite(f_equal(@memory _ _)E:memory t=memory u);reflexivity.
Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yi2u {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache target site args body ls rt v:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->YAx x bs pl rows n bo arr tx log builder msg fence first kb target ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YAx z bs pl rows n bo arr tx log builder msg fence first kb target.
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Gap After Lex Here(Rows&Mode)En Run.
destruct(proj1(YhzH h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mx.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
set(e:=set_locals ls(dec_clock x))in*.
refine(Yi2t e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb target Mx Fr Name(All site x Lex) (Yi2 x e fl ev c d eq_refl Car)L Order(YcT x e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Low Fit Gap After _ Run).
exact(Yi1c bs pl rows n bo arr tx log builder msg fence first kb target x e Low Fit Order Gap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl))Rows Mode).
Qed.
End QcKw.
Module QcKx.
Import QeC Qma Qau QcK0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QgR QEg Qyu QbhI QdA QZ QT Qh2 QCP QaF QaG Qzm Qgo QdD Qiv Qaq QJ Qab QcKf QcK8 QY QN SiteTracker QG.
Import Qer QgL QQ Qao Qac Qai Qba0 Qq2 Qby Qay QbVG QFj QcKg QcKh QcKj QLN Qco Qa0 QcKk Qfg QcD.
Open Scope N_scope.
Import QcKs Qro QcKt QbUW QbUX.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QcKu QcKw QcKn QcKU Qh1.
  Definition write_guard {F}(s:state 64 F)bs tx msg fence first frames:row_guard:=fun _ items=>Ycx s bs tx msg fence first frames ->forall p r,List.In(p,r)frames ->forall base len,YeO s p base len ->forall q,List.In q items ->Yav(Yhzi base len)q.
Definition Yi2v {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=Yi2S s bs pl rows n bo arr tx log builder msg fence first/\ exists ws item old,Yaz s ws item/\ Y6J s bs pl rows n bo arr tx log builder msg fence first old item Gd.
Import QcKB.
Definition Yi2w {F}(s:state 64 F)lower ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):=forall h,reached Yz s opcode h ->Yj h=Yj s ->forall kb cm target,FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->let I:=fun x:state 64 F=>YAx x bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)in forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage") ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->(I x ->I z) /\ (f=strlit "get_storage" ->forall watch,(forall u ol,lreach opcode h YpQ u ->Yi0M(set_locals ol(dec_clock u))msg watch) ->Yi0M(set_locals ls(dec_clock x))msg watch).
Theorem Yi2x input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YlQ s ->Yaw s ->YcC bs tx msg fence first s ev ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,s))) ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yi2v s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2w s lower ev bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev(child&rec&a&b&Fr&Lo&Gap&Stack&L)Core LinksAt Target U P Cut M Journal(Head&cw&item&old&Live&Log&floor&address&lo&items&OK&Rows&Apart)h At E kb cm target Kb Ptr Cell I site fn args x body ls rt v z Cases Lex Call En Run Time.
pose proof(proj1 Stack)as Ch;unfold YF in Ev,Ch;rewrite Ev in Ch;injection Ch as<-.
pose proof(proj1 L)as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yi2O input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(lg&J&_&KeyGap&Before&After).
rewrite Journal in J;injection J as<-.
destruct(Yh8 input ctxt s0 k s D Site)as(block&key&Low&_&BL&Key&Fit).
rewrite Bs in BL;injection BL as<-.
assert(Ks:FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite<-(f_equal(@globals _ _)E:globals h=globals s);exact Kb. }
change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Key.
rewrite Ks in Key;injection Key as<-.
change(2701131776<=w2n kb)in Low.
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Head Ks)as(Order&ws&cache&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b E(conj Stack L))as(St&Lh).
assert(All:forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u Visit.
pose proof(QY.reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Visit))as Hit.
destruct(Yk1 input ctxt s0 k s q u D Site Hit)as(b0&Hb&Sk).
rewrite(Yw5 s u _(proj1 M)Hit),Bs in Hb;injection Hb as<-;exact Sk. }
destruct Cases as[Warm|Other].
- subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
refine(Yi2u h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)site args body ls rt v(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order _(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)KeyGap After Lex Call Pre En Run).
exact All.
- destruct(live_cache_unique s ws cache cw item(proj1 Cache)Live)as(-> & ->).
assert(Initial:Y6J h bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ split;[exact Log|exists floor,address,lo,items;split;[exact OK|split;[|exact Apart]]].
exact(YcX s h bs pl rows n bo arr tx floor log kb address builder msg fence first lo items Before After E(YDb s bs pl rows n bo arr tx floor log old kb address builder msg fence first lo items ltac:(lia)Rows)). }
pose proof(Yi2b h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)Before KeyGap After Initial)as Reads.
destruct Core as(bs0&tx0&B&T&Code&Read).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
assert(Ix:Yd7 s bs pl rows n bo arr tx log builder msg fence first)by exact(conj(proj1 L)(conj Code Read)).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm0&target0&Ptr0&Cell0&Safe&Readable).
assert(Mem:memory h=memory s)by exact(f_equal(@memory _ _)E).
unfold Yl in Ptr0,Cell0;rewrite<-Mem in Ptr0,Cell0.
unfold Yl in Ptr,Cell;rewrite Ptr in Ptr0;injection Ptr0 as<-;rewrite Cell in Cell0;injection Cell0 as<-.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first E Cache)as ChCache.
destruct Other as[Original|Current].
2:{ subst fn.
destruct(LinksAt bs tx Bs Ts)as(_&Linked&_).
assert(HeadLinks:Ygm h tx).
{ apply(proj2(YgV s h tx msg E)).
unfold Ygm;split;apply Linked;cbn[tx_rows List.In];tauto. }
assert(Sep:forall u p ol ort v0 z0,lreach opcode h YpQ u ->QJ.entry_call u(strlit "get_storage_original")read_args p ol ort ->evaluate(p,set_locals ol(dec_clock u))=(Some(panSem.Return v0),z0) ->Y6J(set_locals ol(dec_clock u))bs pl rows n bo arr tx log builder msg fence first kb cache Gd).
{ intros u p ol ort v0 z0 Visit Ent R0.
assert(Here:YN YpQ(strlit "get_storage_original")read_args)by(split;reflexivity).
exact(Reads u YpQ read_args ol Visit Here). }
destruct(Yi2o input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt Gd D Site At U P Cut Work WS Before After Loc(path_mapped _ _ _ _ M At)HeadLinks Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell(Yio s h bs target E Readable)ChCache(YoP s h ws bs E Placed)PW Sep Lex Call En)as(-> &Addr&Links&Transfer&Place&fresh&Prefix&Gaps&Clear).
split;[|intros _;exact Transfer]. intro Pre.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Call En)as Enter.
pose proof(Yi1c bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre))as Init.
exact(Yi2m input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws fresh v D Site(QY.reached_trans _ _ _ _ _ _ At Enter)U P Work WS Before After Prefix Place Gaps Order(Yi2n _ bs pl rows n bo arr tx log builder msg fence first kb h target Gd Init)Addr Init Clear ltac:(lia)Fit KeyGap ltac:(lia) (All site x Lex)Links Run Cut). }
subst fn. split;[|intro Bad;discriminate Bad]. intro Pre.
pose proof(Reads x site args ls Lex Call)as Required.
destruct(Yi2I h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt(path_mapped _ _ _ _ M At)Lh(proj1 St)Fr Kb ltac:(lia)Fit Order All Safe Ptr Cell(Yio s h bs target E Readable)ChCache(YoP s h ws bs E Placed)PW Lex Call En)as(-> &Pc&C&K&Addr).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Call En)as Enter.
refine(Yi2h input ctxt s0 k lower s(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache v D Site(QY.reached_trans _ _ _ _ _ _ At Enter)U P Work WS Before After C Pc Loc Order K Addr _ Required Run Cut).
exact(Yi1c bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)x(set_locals ls(dec_clock x))ltac:(lia)Fit Order KeyGap After eq_refl eq_refl eq_refl(or_introl(fun _ _=>eq_refl)) (proj1 Pre)(proj2 Pre)).
Qed.
Theorem Yi2y input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YF s ev ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YlQ s ->Yaw s ->YcC bs tx msg fence first s ev ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->mapped s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->lower<=clock(snd(evaluate(Yz,s))) ->Yi2v s bs pl rows n bo arr tx log builder msg fence first Gd ->Yi2U start lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros D start Site Ev Warm Core LinksAt Target U P M Journal Cut Source.
pose proof Source as(Head&ws&item&old&_&_&prior&address&lo&items&OK&Rows&_).
refine(Yi2r input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first Gd D Site Ev Warm Core Target M Journal Cut Head ltac:(exists prior,old,address,lo,items;exact(conj OK Rows))_).
intros h At E kb cm target K Ptr Cell I site fn args x body ls rt v z Cases Lex Call Pre En Run Time.
exact(proj1(Yi2x input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd D Site Ev Warm Core LinksAt Target U P Cut M Journal Source h At E kb cm target K Ptr Cell site fn args x body ls rt v z Cases Lex Call En Run Time)Pre).
Qed.
End QcKx.
Module QcKy.
Import QcKU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QcD Qhc Qb97 Qas QZ QbFE Qb9F Qvx Qab Qcy Qer QcKV QcKR Q5P QcKx QeC Qma Qgm QaK Qat Qau Qct.
Open Scope N_scope.
Import ListNotations.
  Lemma Yi2z {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo inner b len:YbL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner -> (forall r,List.In r inner ->forall c k,YV r c k ->YU b len c k) ->YGJ x tx log b len.
Proof.
intros(prior& (count&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv) &_)Safe cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&A).
destruct(Ext hp old fresh warm Lay)as(Group&_).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(Rq&_).
assert(q=r)by exact(Ya9 x hp h q r Rq R A).
subst q;exact(Safe r I c k Seg).
Qed.
Lemma Yi30 {F}(x:state 64 F)frames bs pl rows n bo arr tx log buf address msg fence first lo inner:YbL x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner -> (forall r,List.In r inner ->Yav(fun b len=>exists p q,List.In(p,q)frames/\YeO x p b len)r) ->YTd x frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Rows Safe;split.
- destruct Rows as(prior& (count&H) &_).
exists address,count,prior,inner;exact H.
- intros p q I b len Seg.
refine(Yi2z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _).
intros r InR c k S;apply(Safe r InR b len c k);[exists p,q;auto|exact S].
Qed.
  Theorem Yi31 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item floor kb address lo inner(Gd:row_guard):Yb0 s bs ws item ->sourceBase<=w2n ws ->Ych s ws bs ->w2n bs<=w2n log ->YbL s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner ->Gd address inner ->Yi2v s bs pl rows n bo arr tx log builder msg fence first Gd.
Proof.
intros W Low Place Gap Rows OK.
pose proof Rows as(_& (_&_&_&_&_&Rt&_&Ext&_) &_).
pose proof(Yi1d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)as Head.
split;[exact Head|].
destruct Rt as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Cap&BT&TF&FM&MF&FH&_).
exists ws,item,kb;split.
- exists hp;refine(conj H(conj A(conj Cap(conj Low _)))).
exact(YiZ s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- pose proof(YlI s bs ws item Low W)as Fit.
split.
+intros b len Seg;right;exact(N.le_trans _ _ _(proj2(proj2(Fit b len(or_intror Seg))))Gap).
+exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S;left.
destruct(Ext hp old fresh warm Lay)as(Group&_).
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp _ r c k Group(in_or_app _ _ _(or_introl I))S)as Floor.
specialize(Fit b len(or_intror Seg));lia.
Qed.
Lemma Yi32 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames ws item:Yb0 s bs ws item ->sourceBase<=w2n ws ->Ych s ws bs ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first frames ->Ykn s bs pl rows n bo arr tx log builder msg fence first/\Yi1P s frames.
Proof.
intros W Low Place Rt(owns&_&Above).
split;[exact(Yi1d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W Low Place Rt)|].
pose proof(YlI s bs ws item Low W)as Fit.
destruct Rt as(hp0&os&fs&ws0&_&_&_&BT&TF&FM&_).
destruct W as(K& (_&Sl) &_&_&B&V&Str&T).
intros hp w q C.
destruct(cache_transfer(Yj s)s hp w q eq_refl eq_refl eq_refl C)as(K' & (_&Sl') &_&_&B' &V' &Str' &T').
change(FLOOKUP(globals s)(strlit "ws")=Some(ValWord w))in K'.
rewrite K in K';injection K' as<-.
assert(E:q=item).
{ refine(Ya9 s hp bs q item(conj B'(conj V'(conj Str'(YKU _ _ _ _ _ _ T')))) (conj B(conj V(conj Str(YKU _ _ _ _ _ _ T))))_).
change(Yl s ws 32=panSem.Word(Yq q))in Sl';congruence. }
subst q;intros b len c k(p&r&I&Rel)Seg;right.
pose proof(proj2(Above p r I b len Rel));specialize(Fit c k(or_intror Seg));lia.
Qed.
End QcKy.
Module QcKz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcKO QcK0 Qct Qb0o Qau.
Open Scope N_scope.
Lemma Yi33 {F}(s:state 64 F)msg hp ws item:Yb0 s hp ws item ->w2n ws<=w2n msg ->Yav(Yhzg msg)item ->Yi1I s msg.
Proof.
intros(W& (_&Slot) &_&_&R)Low Apart top w i(W1& (_&Slot1) &_&_&R1).
rewrite W in W1;injection W1 as<-.
rewrite Slot in Slot1;injection Slot1 as Addr.
rewrite<-(Yebw s top i R1),<-Addr,(Yebw s hp item R).
exact(conj Low Apart).
Qed.
End QcKz.
Module QcL0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QEg Qh2 QsT QaF QdH Qab QJ QcKO QcKz Qer QG.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem Yi34 input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ykn s bs pl rows n bo arr tx log builder msg fence first ->Y3U start s ev rec/\Yi1I(Yj s)msg.
Proof.
intros D start Site Links Owner.
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&_&_&_&Kb&_).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Kb)as(_&ws&item&WS&Work&_&Loc&_&Prefix&Apart).
pose proof(YcT s(Yj s)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Frame.
split.
- exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b;split;[exact Links|].
intros key Eq;change(FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord key))in Eq.
unfold QYJ.Yeu in Kb;rewrite Kb in Eq;injection Eq as<-.
exists ws,item;exact(conj Work(conj Apart Frame)).
- destruct Frame as((hp&_&_&_&_&Cache) &_).
pose proof(proj1 Links)as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply(Yi33(Yj s)msg hp ws item Cache ltac:(lia)).
intros c len d size(-> & ->)Seg;exact(proj2(proj2(Loc d size Seg))).
Qed.
End QcL0.
Module QcL1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import Qzq QbOZ QLz QZ QT QU Qem QaF Qao QbE QaU Qbn QbDk QQ Qbz Qbd QJ Qab Qaj QgH QY QN QG QdS Qar.
Import Qcl Qbu Qte Qkg QGK QbSo QbW BBCopy.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate dispatcher.
Theorem Yi35 {F}(start a out:state 64 F)ev rec l op:mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YN7(Yj a)ev rec l ->Yae a ev ->YZ a ->Yer a ->evaluate(Yz,a)=(None,out) ->qbb a ev rec out.
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(Yvw a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32&G64&Gas&Align&_).
assert(Al:YdK a ev)by(eexists;exact(conj H32 Align)).
set(gas:=Y8(memory a)ev 64)in*.
set(height:=Y8(memory a)ev 16).
assert(H16:Yl a ev 16=Word height)by apply Ybt.
set(P:=qbb a ev rec).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y)by(intros;apply(YhJ a x y ev rec);assumption).
set(en_d:=YaY a(n2w op)).
pose proof(YiG _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQ0 en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(YeA a en ev rec MG St)as Sen.
assert(W:YN7 en ev rec l)by(change(YN7(Yj en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yae en ev)by exact(Yee a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaI in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y5X en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YnH a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
pose proof(YgCq start en ev rec l _ gas height Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaZ o)by(destruct o;[exact Fl|contradiction Fl]).
destruct(PP en o zz(reached_root _ _)L0 Body Lf)as((Sz&_) &Bz&_&Oz&_).
refine(conj(conj Sz _)Bz);intros c A;rewrite(Oz c A);exact(f_equal(fun m=>m c)Mem). }
split;[exact(Y7R a out ev rec _ Fetch M Fe Gap(fun z r E G=>proj1(Transfer z r E G))Call)|].
refine(proj2(YdcZ a out ev rec _ Fetch M Fe Gap(conj(proj1 St)Bf)_ Call)).
intros z r E Fz;destruct(Transfer z r E Fz)as((Sz&_) &Bz);exact(conj(proj1 Sz)Bz).
Qed.
End QcL1.
Module QcL2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import QbOZ QLz QZ QT QU Qe0 Qem QaF Qaa Qao QbE QaU Qbn QbDk QQ Qbz Qbd QJ Qab Qaj QgH QY QN QG QdS Qar QbSm Qae Qad QbSp QbB4 Qf6 QfN Qaz Qap QbW.
Import QaQ QbSl Qcl Qbu QbSr BBCopy QcL1.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yi36 {F}(start a out:state 64 F)ev rec l op(hp:word 64) (Q:word 64->Prop):YHm a ev l hp Q ->mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YN7(Yj a)ev rec l ->Yae a ev ->YZ a ->Yer a ->evaluate(Yz,a)=(None,out) ->YgCy a out ev rec hp Q.
Proof.
intros Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call.
destruct(Yvw a ev Bf Ba(Ready ev(proj1(proj1 St))))as(H32&G64&Gas&AlignLen&_).
assert(Al:YdK a ev)by(eexists;exact(conj H32 AlignLen)).
set(gas:=Y8(memory a)ev 64)in*.
set(height:=Y8(memory a)ev 16).
assert(H16:Yl a ev 16=Word height)by apply Ybt.
pose proof Storage as(data&count&cap&H&Hi&_&_&_&_&_&_&Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c A;exact(proj1(Cells c A))).
set(P:=fun z:state 64 F=>YgCy a(Yj z)ev rec hp Q).
assert(Pcl:forall x y,Yj y=Yj x ->P x ->P y)by(unfold P;intros x y E;now rewrite E).
set(en_d:=YaY a(n2w op)).
pose proof(YiG _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfQ0 en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yj en=Yj a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yx en=Yx a)by(unfold Yx;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(reached_trans _ _ _ _ _ _ Dispatch R)as Root.
pose proof(YeA a en ev rec MG St)as Sen.
assert(W:YN7 en ev rec l)by(change(YN7(Yj en)ev rec l);rewrite SFa;exact Logs).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yae en ev)by exact(Yee a en ev MG Bf).
assert(Baen:YZ en)by(unfold YZ,YaI in*;rewrite G;exact Ba).
assert(H16e:Yl en ev 16=Word height)by(unfold Yl in*;rewrite Mem;exact H16).
assert(G64e:Yl en ev 64=Word gas)by(unfold Yl in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y5X en ev rec l en).
{ split;[exact(conj Sen W)|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YnH a a en ev rec MG(conj(conj St Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yn en hp)by(unfold Yn;rewrite G;exact H).
pose proof(YgCt start en ev rec l _ gas height hp Q Hen Hi Below Ms Root Men Fe Gap Nt Nb Ev Baen H16e G64e Gas)as PP.
assert(Lf:YaZ o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)Q en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgCj|]. change(YHm(Yj en)ev l hp Q);rewrite SFa;exact Storage. }
destruct(PP en o zz(reached_root _ _)Init Body Lf)as(((Sz&_) &_&Arena&_) &B&T&Keep&Slots&stop&Le&_&_&_&_&Hs&Lim&_).
destruct Arena as(h&fp&sp& (Hh&_) &_&_&_&_&_&Align&_).
unfold Yn in Hs;rewrite Hh in Hs;injection Hs as<-.
rewrite G in B,T;rewrite Mem in Keep;unfold Yl in Slots;rewrite Mem in Slots.
exact(conj(proj1 Sz)(conj B(conj T(conj Keep(conj Slots(ex_intro _ h(conj Hh(conj Align(conj Le Lim))))))))). }
destruct(YaC YE Yz a)as(kk&W).
destruct(Yg2 a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Transfer z _ Run Logic.I).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Mz:mapped z)by exact(YI _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(Yie u out exn(proj1 Mz)Er Handler)as(err&ls&v&rv& -> &Arg&Body&End).
set(entry:=set_locals ls(dec_clock u))in*.
assert(Pre:YgCy a entry ev rec hp Q)by exact(Transfer z _ Run eq_refl).
destruct Pre as((Ev&Cur&Empty&_) &B&T&Keep&Slots&stop&Hs&Align&Bounds).
destruct(YoY entry v ev rec err rv(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Body)as(Keys&Words).
pose proof(YcS a ev rec St)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(MemO:memory out=memory v)by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals v)by exact(f_equal(@globals 64 F)End).
split;[exact(proj1(proj1(proj1(Yi35 start a out ev rec l op Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call))))|].
rewrite GO,(Keys(strlit "bs")ltac:(cbn;tauto)),(Keys(strlit "ts")ltac:(cbn;tauto)).
split;[exact B|split;[exact T|split]].
+intros c A;rewrite MemO,Words;[exact(Keep c A)|].
specialize(Below c A);split;[intros i I E;subst c;rewrite Off in Below by(cbn in I;intuition lia);lia|intros ->;lia].
+split.
*intros i I;rewrite<-(Slots i I);unfold Yl;rewrite MemO;apply Words;split.
-- intros j' J' E;apply(f_equal w2n)in E;rewrite !Off in E by(cbn in J';intuition lia);cbn in J';intuition lia.
-- intro E;apply(f_equal w2n)in E;rewrite Off,R32 in E by lia;lia.
*exists stop;split;[unfold Yn;rewrite GO,Keys by(cbn;tauto);exact Hs|exact(conj Align Bounds)].
Qed.
  Definition Yi37 {F}(a:state 64 F)ev(msg:word 64):=forall l data,Yl a ev 88=panSem.Word l ->Yl a l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+40<=w2n data.
Lemma Yi38 {F}(start a out:state 64 F)ev rec l op bs tx msg fence first owns:mapped start ->reached QG.entry_call start Yz a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YN7(Yj a)ev rec l ->Yae a ev ->YZ a ->Yer a ->evaluate(Yz,a)=(None,out) ->Y7 a bs tx msg fence first owns ->Yl out ev 112=Yl a ev 112/\ (Yi37 a ev msg ->Yl out msg 32=Yl a msg 32).
Proof.
intros Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call(hp&old&fresh&warm&H&_&Max&_&_&_&Size&Room&_).
change(w2n Yy)with scratchStart in Max.
assert(Storage:YHm a ev l hp(fun c=>Yi37 a ev msg/\c=(msg+n2w 32)%w)).
{ change(YN7 a ev rec l)in Logs.
destruct Logs as((_&l' &data&n&cap&Slot&Vec&Low&High&Pos&Fit&End&_) &_&Ptr).
rewrite Ptr in Slot;injection Slot as<-.
exists data,n,cap;refine(conj H(conj Max(conj Vec(conj Pos(conj Fit(conj Low(conj High(conj End _)))))))).
intros c(Floor& ->);rewrite Yo by(pose proof(w2n_lt hp);lia).
split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(Floor l data Ptr(proj1 Vec)Heap);lia. }
destruct(Yi36 start a out ev rec l op hp _ Storage Ms Site Range Fetch M Fe Gap St Logs Bf Ba Ready Call)as(_&_&_&Keep&Slots&_).
exact(conj(Slots 112(or_introl eq_refl))(fun Floor=>Keep _(conj Floor eq_refl))).
Qed.
End QcL2.
Module QcL3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QbOZ QZ QfB QcKW QcL2 Qma Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Lemma Yi39 {F}(x s:state 64 F)ev msg rec l:memory s=memory x ->Yi1f x ev msg ->YN7(Yj s)ev rec l ->Yi37 s ev msg.
Proof.
intros E Floor((_&Log) &_)p d Slot Ptr Low.
pose proof(Yi1g x s ev msg _ E Floor Log p d Slot Ptr Low);lia.
Qed.
Lemma Yi3A {F}(x s:state 64 F)ev msg rec:memory s=memory x ->Yi1f x ev msg ->YcF s ev rec -> (forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+176<=w2n data) /\ (forall b len,YeO s ev b len ->w2n msg+176<=w2n b).
Proof.
intros E Floor(tab&keys&nodes&ord&cap&size&stride&_&_&_&Owned&_).
split;[exact(Yi1g x s ev msg _ E Floor Owned)|].
intros base len R;apply(Floor base len);left.
unfold YeO,Yl in R;now rewrite E in R.
Qed.
End QcL3.
Module QcL4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgx QbQr Ql8 Qaw QdZ Ql9 Qe0 QbW QaF Qao QaG QbE Qfs QbQt Qns QmA QQ QbQs Qnu QUw QWg Qmg QGv QdM QbQq QhK QJ QN QG Qkj QkE Qmp Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma Yi3B input ctxt s0 k a u v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ynd a v ->eval a Yaq=Some(ValWord(n2w v)) ->evaluate(Yz,a)=(None,u) ->mapped a ->YZ a ->YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->YdO a u ev rec/\Yae u ev.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap.
pose proof(YcS a ev rec L)as Lo.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- exact(Yg5m input ctxt s0 k a u ev rec D Site Fetch Ma Fr Gap Lo L Buf Arena(YUi start a M(Yac guestAst _ s0 D)Site)Body).
- destruct(Yvw a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+exact(Yg5g input ctxt s0 k a u true ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg5g input ctxt s0 k a u false ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg5d input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap L Buf Arena Lc Gc Gc2 Alc Rfc Body).
+exact(Yg5j input ctxt s0 k a u ev rec _ _ D Site Fetch Ma Fr Gap Lo L Buf Arena Lc Gc Gc2 Alc Rfc Body).
- pose proof(YfLb a u ev rec Fetch Ma Fr Gap L Buf Arena Body)as B.
split;[exact B|].
destruct(YfTZ a u Ma Arena Fetch Body(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap(conj(proj1 L)Buf))))))as(p&r&_&_& (A&_) &Out).
pose proof(proj1(proj1(proj1 B)))as Act.
unfold YF in Act,A;rewrite Act in A;injection A as<-;exact Out.
- exact(Yg5W input ctxt s0 k a u rev ev rec D Site Fetch Ma Fr Gap L Buf Arena Body).
- destruct(Ye2V a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+exact(YfMh true a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
+exact(YfMh false a u ev rec cur gas Fetch Ma Fr Gap L Buf Arena Len Gas(or_introl Cap)Align Roof Body).
Qed.
Lemma Yi3C input ctxt s0 k a u v ev rec l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Ynd a v ->eval a Yaq=Some(ValWord(n2w v)) ->evaluate(Yz,a)=(None,u) ->mapped a ->YZ a ->YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->placeP a ev rec l ->placeP u ev rec l/\ forall x,YmS ev rec x ->Ye9 ev rec x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w -> (forall i,List.In i YSI ->YmA(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory u x=memory a x.
Proof.
intros D start M Site Test Fetch Body Ma Arena L Buf Fr Gap Place.
pose proof(YcS a ev rec L)as Lo.
pose proof(YUi start a M(Yac guestAst _ s0 D)Site)as ReadyK.
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy&Ready)|[->|[(rev& ->)|(Store&Check)]]]].
- split;[exact(YfWV input ctxt s0 k a u ev rec l D Site Fetch Ma Fr Gap Lo Buf Arena Place ReadyK Body)|].
intros x C H R N32 N40 _ P.
exact(YfWU input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(Yvw a ev Buf Arena(Ready ev E))as(Lc&Gc&Gc2&Alc&Rfc).
destruct Copy as[->|[->|[->| ->]]].
+split;[exact(YfOB input ctxt s0 k a u true ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(YfOA input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+split;[exact(YfOB input ctxt s0 k a u false ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Place Body)|].
intros x C H R N32 N40 _ P.
exact(YfOA input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+split;[exact(YfNt input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(YfNs input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+split;[exact(YfU0 input ctxt s0 k a u ev rec l _ _ D Site Fetch Ma Fr Gap Lo Buf Arena Place Lc Gc Gc2 Alc Rfc Body)|].
intros x C H R N32 N40 _ P.
exact(YfTz input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- split;[exact(YfM0 a u ev rec l Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 _ P;exact(YfLz a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- split;[exact(YfNV input ctxt s0 k a u rev ev rec l D Site Fetch Ma Fr Gap Buf Arena Place Body)|].
intros x C H R N32 N40 O P;exact(YfNU input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 O Buf Arena P Body).
- destruct(Ye2V a ev rec Fr(proj1 L)Buf(Check ev E))as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct Store as[->| ->].
+split;[exact(YfN7 a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(YfN6 a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+split;[exact(YfMx a u ev rec l cur gas Fetch Ma Fr Gap Buf Arena Len Gas Cap Align Roof Place Body)|].
intros x C H R N32 N40 _ P;exact(YfMw a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QcL4.
Module QcL5.
Import QnF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QUg Q0J QbFY QL8 Qzq Qbax QbYk Qgw Q94 QUO Qag QdZ Qgz Qe0 QdU QaF Qaa QfB QbN Qah Qa7 QlC Qayy Qzy Qzm Qfs QQ Qbz Qbd QwD QAt QgC QJ QcKX QJR Qma QaQ QN Qat QG Qkj Qay Qby Qgr Qae QU3 QbEC Qad QbE Qar QcL4 Qgx Qan QhK QdM Qaw QmA.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst dispatcher.
  Theorem Yi3D input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->(((Yk3 byte \/w2n byte=64) \/w2n byte=92) \/Ynd a(w2n byte)) ->w2n YG<=w2n bs -> (Ynd a(w2n byte) ->Yae a ev) ->YZ a ->eval a Yaq=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaH a ev rec tail ->Y7 a bs tx msg fence first owns ->evaluate(Yz,a)=(None,out) ->Ytb a msg ->Yi1r a PropertyOfSegment -> (forall x,Yev a ev x ->memory out x=memory a x) /\ xinv ev rec tail l out/\ Yei a out ev rec/\ Yi1r out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
pose proof Live as(_&Ps&_).
pose proof Live as(Sx& (Act&Tl&_) &Pl&L88).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y73 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Obs:Yei a out ev rec).
{ destruct Cases as[Cases|LoadOp].
2:{ exact(proj2(proj1(Yi3B input ctxt s0 k a out _ ev rec D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap))). }
destruct Cases as[Arith|Tload].
- assert(Price:Y2j(n2w(w2n byte))=true).
{ destruct Arith as[Ar|Eq];[exact(proj2(YgVC byte Ar))|rewrite Eq;vm_compute;reflexivity]. }
exact(proj2(YU8 input ctxt s0 k a out ev rec _ D Site Price Fetch M Fe Gap Sx Call)).
- change(eval a Yaq=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
exact(proj2(YfSU input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)). }
assert(Effects:placeP out ev rec l/\ FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") /\ (forall x,w2n msg+176<=w2n x ->w2n x+8<=w2n hp ->memory out x=memory a x) /\ (forall x,YmS ev rec x ->Ye9 ev rec x ->scratchStart<=w2n x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w -> (forall i,List.In i YSI ->YmA(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x)).
{ destruct Cases as[Cases|LoadOp].
2:{ destruct(Yi3C input ctxt s0 k a out _ ev rec l D Ms Site LoadOp Fetch Call M Arena Sx(Buf LoadOp)Fe Gap(conj Sx(conj Pl L88)))as(Placed&Protect).
pose proof(YUi start a Ms(Yac guestAst _ s0 D)Site)as Rdy.
destruct(YgE2 input ctxt s0 k a out _ ev rec hp D Site LoadOp Rdy M Arena Sx(Buf LoadOp)Fetch Fe Low Gap Hp Hi Call)as(_&Keys&Wint).
split;[exact Placed|split;[exact(Keys(strlit "heap_ptr")(or_introl eq_refl))|split]].
- intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
- intros x Cls Hd _;exact(Protect x Cls Hd). }
destruct Cases as[Cases|Tload].
2:{ change(eval a Yaq=Some(ValWord(n2w(w2n byte))))in Fetch;rewrite Tload in Fetch.
destruct(YLM input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk1 input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YD bs)+52<=scratchStart)by lia.
split;[exact(YfSZ input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)|].
destruct(Y9d input ctxt s0 k a out ev rec kb(YD bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
- intros x L H;exact(Wint x ltac:(split;right;lia)ltac:(lia)).
- intros x Cls Hd Sa _ _ _ _ Cell;exact(YfSY input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa Cell Call). }
destruct Cases as[Ar|Eq].
- pose proof(proj1(YgVC byte Ar))as Check.
split;[exact(YfZR input ctxt s0 k a out ev rec l ws _ D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)|].
destruct(YfZT input ctxt s0 k a out ev rec _ ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+intros x Cls Hd Sa _ _ _ _ Cell;exact(YfZP input ctxt s0 k a out ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)Cell Call).
- assert(Check:YfID(n2w(w2n byte))=true)by(rewrite Eq;exact ancestor_byte_checked).
assert(Lb:w2n bs+80<=scratchStart)by lia.
split;[exact(YfLf start a out ev rec l bs _ Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)|].
destruct(YfLh start a out ev rec _ bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
split;[exact(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto))|split].
+intros x L H;exact(Wint x ltac:(lia)ltac:(lia)).
+intros x Cls Hd Sa _ _ _ _ Cell;exact(YfLe start a out ev rec x bs _ Ms Site Check Fetch Fe Gap Cls Hd Bs Lb ltac:(right;lia)Cell Call). }
destruct Effects as((Wo&Plo&L88o) &Heap&Wint&High).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
  assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n msg+176<=w2n x/\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
pose proof(FloorAtInput ev rec tail Chain p r I b len(or_introl Rs))as Mb.
assert(Pp:YC4 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfh a ev rec Act)|exact(Yfh a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
assert(Keep:forall x,Yev a ev x ->memory out x=memory a x).
{ intros x A.
destruct(YzO a ev rec hp x(Yfh a ev rec Act)Fe Hp A)as[Hlow|X].
{ destruct(YK6 a ev rec hp x(Yfh a ev rec Act)Fe Hp A Hlow)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2). }
pose proof(YTI a ev rec base(w2n cap)hp(Yfh a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLi ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YSI ->YmA(w2n ev+i)8 x).
{ intros i I;unfold YmA;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(High x Cls Hd Sa(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out(conj Sx(conj(Ba x Bm)eq_refl))).
}
split;[exact Keep|].
split.
2:{ split;[exact Obs|].
refine(Yi1s a out ev rec tail root stack PropertyOfSegment Chain N Tl Old(proj1 Wo)Obs(Yi1o a out ev rec(proj1 Chain) (proj1(proj1 Wo))Fe Act(fun x A _=>Keep x A))_).
intros b0 len0 Alloc.
refine(YgRG a out ev rec Fe Act(fun a A _=>Keep a A)b0 len0 Alloc).
}
split;[exact Wo|split;[|exact(conj Plo L88o)]].
apply(YUt a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite Heap;exact(conj H Bd).
- exact Keep.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.
Theorem Yi3E input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(byte:word 8)bs tx msg fence first owns PropertyOfSegment:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->(((Yk3 byte \/w2n byte=64) \/w2n byte=92) \/Ynd a(w2n byte)) ->w2n YG<=w2n bs ->Yae a ev ->YZ a ->eval a Yaq=Some(ValWord(w2w byte)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaH a ev rec tail ->Y7 a bs tx msg fence first owns ->evaluate(Yz,a)=(None,out) ->Ytb a msg ->Yi1r a PropertyOfSegment ->xinv ev rec tail l out/\ Yei a out ev rec/\ Yi1r out PropertyOfSegment.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N Live Chain Rt Call FloorAtInput Old.
exact(proj2(Yi3D input ctxt s0 k a out root stack ev rec tail l byte bs tx msg fence first owns PropertyOfSegment D Site Cases Front(fun _=>Buf)Arena Fetch M N Live Chain Rt Call FloorAtInput Old)).
Qed.
End QcL5.
Module QcL6.
Import QnF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QbFY Qlz Qgx Qaw Qe0 QbW Qan QaF Qao QbE Qah QmA QQ Qb5 QJ QaQ Qds QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yi3F input ctxt s0 k a out ev rec(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (Yfd a op \/Ynd a(w2n op)) ->w2n YG<=w2n bs ->Yae a ev ->YZ a ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->evaluate(Yz,a)=(None,out) ->Yfm a out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M Fe Gap X Rt Prefix Run.
pose proof Rt as(hp&os&fs&ws&Hp&_&Max&_).
pose proof(YcS a ev rec X)as Low.
assert(Effect:(forall key,List.In key YmU ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\ forall p,w2n bs<=w2n p ->w2n p+8<=w2n hp ->memory out p=memory a p).
{ destruct Cases as[Price|Mem].
- destruct(YGU a out ev rec hp op Price Fetch M Fe Low Gap(proj1 X)Hp Max Run)as(_&Keys&Write).
split;[intros key I;apply Keys;apply in_or_app;now left|intros p _ End;exact(Write p End)].
- assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YgE2 input ctxt s0 k a out(w2n op)ev rec hp D Site Mem(YUi start a Ms(Yac guestAst _ s0 D)Site)M Arena X Buf Fetch Fe Low Gap Hp Max Run)as(_&Keys&Write).
split;[exact Keys|intros p L End;exact(Write p(N.le_trans _ _ _ Front L)End)]. }
destruct Effect as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
intros extra T;exists extra;split;[|auto].
refine(YfZV a out bs tx msg fence first extra owns(w2n bs)T Rt Prefix(N.le_refl _)_ _ _ Dom Be _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros h H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;exact Keep.
Qed.
Import Qgw QbN Qbz QcKX Qlq QcL5 QJR QdU.
Lemma Yi3G input ctxt s0 k a out root stack ev rec tail l(op:word 8)bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> ((Yk3 op \/w2n op=64 \/w2n op=92) \/Yfd a op \/Ynd a(w2n op)) ->w2n YG<=w2n bs ->Yae a ev ->YZ a ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YaH a ev rec tail ->Y7 a bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->evaluate(Yz,a)=(None,out) ->Ytb a msg ->Ys2 a bs tx msg fence first ->YuD a -> ((Yk3 op \/w2n op=64 \/w2n op=92) ->Yfm a out bs tx msg fence first) ->Ys2 out bs tx msg fence first.
Proof.
intros D start Site Cases Front Buf Arena Fetch M N X C Rt Prefix Run Old Own Order Read.
refine(Yi1y a out bs tx msg fence first Own _ _).
- destruct Cases as[Ar|Other];[exact(Read Ar)|].
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
exact(Yi3F input ctxt s0 k a out ev rec op bs tx msg fence first owns D Site Other Front Buf Arena Fetch M Fe Gap(proj1 X)Rt Prefix Run).
- intros Q Prev.
destruct Cases as[Ar|[Price|Mem]].
+refine(proj1(proj2(proj2(Yi3E input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q D Site _ Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order)))));tauto.
+pose proof Rt as(hp&os&fs&ws&Hp&_&Max&_).
exact(proj1(proj2(proj2(Yi1w input ctxt s0 k a out root stack ev rec tail op hp l Q D Site Price Fetch M N X Hp Max C Run(conj Prev Order))))).
+exact(proj1(proj2(proj2(Yi3E input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first owns Q D Site(or_intror Mem)Front Buf Arena Fetch M N X C Rt Run Old(conj Prev Order))))).
Qed.
End QcL6.
Module Q6J.
Import QZ QnF Qkr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgw Qb3 Qgz QjT Qhw QdU QmN QaF Qaa Qcp FrameIterationWork Qa4 QbT Qam QbN QaG Qbq QaR QaH Qbz QhM QC0 Qaz QbE0 Qb5 QJ Qab Qha QcKX QJR QN QG Qap Qa3 QDb.
Import QcI Qgx.
Import QeO BBCopy QkE.
Import Qlq Qlz.
Import BBPc Qkr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi3H(s t:S)Q:Yj t=Yj s ->YOL s Q ->YOL t Q.
Proof.
intros Frame Old ev rec tail(E&R&Ch)p r I b len Item.
rewrite(f_equal(@globals 64 _)Frame:globals t=globals s)in E,R.
pose proof(YhF t s ev rec _(eq_sym(f_equal(@memory 64 _)Frame))Ch)as Chain.
apply(Old ev rec tail(conj E(conj R Chain))p r I b len).
change(YcH(Yj s)p b len);rewrite<-Frame;exact Item.
Qed.
Lemma YzE(s t:S)msg:Yj t=Yj s ->Ytb s msg ->Ytb t msg.
Proof. exact(Yi3H s t(Yi1p msg)). Qed.
Lemma YB9(s t:S)bs tx msg fence first:Yj t=Yj s ->Ys2 s bs tx msg fence first ->Ys2 t bs tx msg fence first.
Proof.
intros Same(owns&R&All);exists owns.
exact(conj(Ya4 s t bs tx msg fence first Same owns R) (Yi3H s t owns Same All)).
Qed.
Definition Yi3I(start:S)bs tx msg fence first(Live:S->Prop):=forall x a u(op:word 8),Live x ->(Yk3 op \/w2n op=64 \/w2n op=92) ->Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yfm a u bs tx msg fence first.
Theorem Yi3J {F}(start s t:state 64 F)ev rec tail l:Yvm start s ->YaH s ev rec tail ->clock t<=clock s ->Yei s t ev rec ->xinv ev rec tail l t ->Yvm start t.
Proof.
intros(B&X)Cs Time Obs Xt.
pose proof B as(ev0&rec0&tail0&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof Cs as(E&R&C).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Ymx s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_&Pk).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(YXf start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp&La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(YfE3 s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0&Xs) &_).
pose proof Xs as(_&(_&Tl&_) &_).
pose proof(YfR9 s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St&_).
pose proof(proj1 St)as(Et&Crt&_).
assert(Ct':YaH t ev rec tail)by exact(conj Et(conj Crt Sp)).
split.
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' &R' &C').
unfold YF in Et;rewrite Et in E';injection E' as<-;rewrite Crt in R';injection R' as<-.
pose proof(Ymx t ev rec _ Sp _ C')as Eq2;injection Eq2 as<-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.
Definition packet_live {F}(Live:state 64 F->Prop) (start:state 64 F)bs tx msg fence first x:=Live x/\Yvm start x/\Ytb x msg/\Ys2 x bs tx msg fence first/\YuD x.
Lemma Yi3K {F}(Live:state 64 F->Prop)start bs tx msg fence first head x:live_history(packet_live Live start bs tx msg fence first)head x ->live_history Live head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- exact(history_next _ _ a b IH Past On Run(proj1 La) (fun On'=>proj1(Lb On'))).
Qed.
Definition Yi3L {F}(head:state 64 F)lower(Live:state 64 F->Prop):=forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<=clock x ->live_history Live head x ->forall a(op:word 8),Yj a=Yj x ->reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->List.In(w2n op)YgB3 ->Yer a/\forall ev,YF a ev ->YMg(memory a)ev=true.
Lemma Yi3M {F}(a:state 64 F)(op:word 8): ~(((Yk3 op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)) -> ~Yfd a op -> (List.In(w2n op)YgB3 ->Yer a/\forall ev,YF a ev ->YMg(memory a)ev=true) ->List.In(w2n op)YfS.
Proof.
intros Ex P Ranges.
assert(N:~Yk3 op)by(intro Ar;apply Ex;left;left;now left).
assert(B:w2n op<>64)by(intro H;apply Ex;left;left;now right).
assert(T:w2n op<>92)by(intro H;apply Ex;left;now right).
assert(No:~Ynd a(w2n op))by(intro H;apply Ex;now right).
destruct(YgBF a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C&St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold YgB3 in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.
Definition Yi3N {F}(start head:state 64 F)lower bs tx msg fence first(Live Aux:state 64 F->Prop):=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->Live x ->live_history Live head x ->Live y ->lower<=clock y ->source_work YE YR(dec_clock x)=Some j ->Aux x ->YbZ start x ->Yvm start x ->Ytb x msg ->Ys2 x bs tx msg fence first ->YuD x -> (YbH(dec_clock x)y j ->Yl y msg 32=Yl x msg 32/\Yvm start y/\Ytb y msg/\Ys2 y bs tx msg fence first/\YuD y) /\ (forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->~(((Yk3 op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u ->reached driver head Yz a ->lower<=clock u -> ~YbH(dec_clock x)y j ->y=Yks(dec_clock x)u pc -> ~Yfd a op ->List.In(w2n op)YfS ->Yvm start y/\Ytb y msg/\Ys2 y bs tx msg fence first/\YuD y).
End Q6J.
Module QcL7.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc QbZ5 QbYH QbYK QbZ2 QbvV QbvX QbvY QbsE QAV Qbvd Qbvb QbZg QbY5 QbZ1 Qbl5 Qbvg Qbvh QbYJ Qqq Qbi9 QbiB QdA QFl QJD QbiE Qh1 Qcj QZ QT Qa2 Qky Qan QaF Qaa QfB QaG QbE Qah Qch QaU QsY QaM QQ Qa9 Qbz Qac Qai Qaq QJ QaV Qab Qbu Qma QY QN Qat Qdf SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yi3O input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yko s bs tx msg fence first ev -> (forall h mid,reached main start opcode h ->Yj h=Yj s ->caller_path emit_mark YgSH mid opcode h ->forall b len,YeO s ev b len ->forall p,YC b len p ->memory mid p=memory s p) ->forall h site args x,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->YgH x/\YgPu s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(YgSM h x site args(fun u=>YgH u/\YgPu s u ev tx msg)Mh _ _ _ At Here).
- intros u v Data Dom Be(Range&Pre).
split;[apply(Yb2d u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(YgPv s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YLc input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Hp&Al&Max&BT' &TF' &FM' &MF' &FH' &_).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgQ3 s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' &len&Seg&Word)].
+exact(proj2(proj2(Prefix p Watch))).
+exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_&Pre).
pose proof(YLc input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h u q argv Trail Name))as Prefix.
pose proof(YG8 s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YgPQ s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YgPw input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log builder msg fence first q argv body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor) (proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.
Theorem Yi3P input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yko s bs tx msg fence first ev ->forall h t r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Yae h ev ->Yae t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOm ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh6n input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YLc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTO input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi3O input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y2o input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSP s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr")22)opcode=true)by(vm_compute;reflexivity).
pose proof(YbN _ _(YbK(strlit "frame_mem_ptr")22)_ GL h t r(proj1(path_mapped _ _ _ _ M Hit))Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off[24;32;40] ->Yl t ev off=Yl h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
refine(YgoB h t ev r lower(ev+n2w off)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w off)%w ltac:(lia)). }
unfold Yae,Y8;unfold Yl in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.
Theorem Yi3Q input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yko s bs tx msg fence first ev ->Yae s ev -> (forall h site args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->rj_inv s ev rec tail l bs tx msg fence first x ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv s ev rec tail l bs tx msg fence first z) ->forall t,evaluate(Yz,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Emit t Call.
pose proof(proj1 B)as N.
refine(YhDa main start s t root stack ev rec tail l bs tx msg fence first Site Fetch(path_mapped _ _ _ _ M Site)N _ Call).
intros h y r Hit Eq Run Flow.
pose proof(YaP _ _ _ _ Hit)as Tick;rewrite Run in Tick;cbn[snd]in Tick.
assert(Low:lower<=clock y)by exact(N.le_trans _ _ _ Time Tick).
split.
2:{ refine(Yi3P input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log h y r Hit Eq Run Flow Low _).
change(Yae(Yj h)ev);rewrite Eq;exact Buf. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(J:rj_inv s ev rec tail l bs tx msg fence first y).
{ refine(YhDb h y s root stack ev rec tail l bs tx msg fence first r lower Mh N _(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq(proj1(proj2 B)))Run Flow Low).
intros site f args x body ls rt v z Name At Here Ix En Body Bound.
pose proof(YhDl input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq)as Q.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
1-4:exact(Q ltac:(cbn[Qbvb.YhDi map In];auto)At Here En Body Bound Ix).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Ix En Body Bound).
- assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 B)))))).
exact(YhDY s h x z root stack ev rec tail l bs tx msg fence first site args body ls rt v Mh Eh N Ix At Here En Body). }
destruct J as(X&C&Obs);split;[exact X|split;[exact C|]].
intros addr H;rewrite(Obs addr H);symmetry;exact(f_equal(fun x=>memory x addr)Eq).
Qed.
Theorem Yi3R input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yko s bs tx msg fence first ev ->Yae s ev ->YVH s ev tail ->forall t,evaluate(Yz,s)=(None,t) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf Apart t Call.
pose proof(proj1 B)as N.
refine(Yi3Q input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log Buf _ t Call).
intros h site args x body ls rt v z Hit Eq At Here J En Run Bound.
pose proof(YgtB input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h x site args At Here))as Rel.
pose proof(Ygny input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
pose proof(proj1(proj1(proj2 B)))as X.
pose proof(YG8 s x ev l(proj2(proj2(proj2 X))) (fun p W=>proj2(Prefix p W)))as Header.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Hit)(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
exact(YhDo input ctxt initial k y z s root stack ev rec tail l bs tx msg fence first v D Map(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))N(Yj0 x y s root stack ev rec tail l bs tx msg fence first N eq_refl J) (YhDp s y root stack ev rec tail l bs tx msg fence first N(proj1(proj2 X)) (Yj0 x y s root stack ev rec tail l bs tx msg fence first N eq_refl J)Log Apart(Yq2 s x y _ _ _ _ _ Rel(YwG x y _ _ _ _ _ eq_refl))Header)Run).
Qed.
End QcL7.
Module QgZ.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc Qqq QdA QJD QT QaF QbE Qah QaM QQ Qbz Qac Qai QJ Qab QN Qdf SiteTracker QG.
Import SourceSemantics.
Import QcL7 Qzy QbEy Qkg Qah QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YuX(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=exists root stack tail l bs pl rows n bo arr tx log builder msg fence first a b,Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s/\ YcC bs tx msg fence first s ev/\ Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ Yko s bs tx msg fence first ev/\YVH s ev tail.
Theorem Yi3S input ctxt s0 k s t ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YuX s ev rec ->Yae s ev ->qbb s ev rec t.
Proof.
intros D start U P Site Fetch Run Time(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B0&Loc&Init&Journal&Log&Apart)Pb.
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQC input ctxt s0 k s D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct(Yi3R input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B0 Loc Order Floor Cut Init Journal Log Pb Apart t Run)as(((X&_) &_&Obs) &Bt).
exact(conj(conj X Obs)Bt).
Qed.
End QgZ.
Module QcL8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QbS5 QJ QN QCI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import ReachKey Q0h Qab Qao.
End QcL8.
Module QcL9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu QIc Qas QT QU Q0w Q52 Qbe Qao Qbp QQ Q3X Q8h QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qbk Qbd4.
Lemma Yi3T(g x:S)val ev:mapped g ->YdFI g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val -> (forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->reached YVi g delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros M Priced Dl Project At.
destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold YVi in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>cbn[eval]in Eq;rewrite Dl in Eq;destruct Priced as[(other& ->)|(key&fee&R&Rel)]; [injection Eq as<-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as<-]end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(Ya5 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_&Run).
destruct(Ydi g x None _ _ Run)as(b&ls&sh&ret&u&_&_&_&Loc).
exists key;unfold Ya;rewrite Loc;exact Word.
Qed.
Lemma Yi3U op(mid x:S)val ev: (op=244 \/op=250) ->mapped mid ->YdFI mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(YdFQ op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya5 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(Yi3T g x val ev M(YXg mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaT.
- match goal with Run:evaluate(YVi,g)=(None,u)|-_=>pose proof(YI _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Ygaa _ _ _ _(proj1(proj2(Ygab op Op)))Mu R eq_refl)as(Bad&_).
destruct Op as[->| ->];discriminate Bad.
Qed.
End QcL9.
Module QcLA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qay QT QN QQ Qao QaK Qvw Qv2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import Qkg QbO2 QEJ Qa2 QajV Qkl Ql7 QAE.
Local Abbreviation gc:=(Yh guestFn_get_code).
Lemma Yi3V {F}(x z:state 64 F)r:panSem.code x=Yi ->evaluate(gc,x)=(r,z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];try match goal with|- FLOOKUP _ ?k=_=>exact(YbN k _(YbK k 16)(gc)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.
Theorem Yi3W {F}(s t o:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(gc,s)=(Some(panSem.Return ret),t) ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros buf RM Lo Hi M B Run Fe Gap(Banks&Buffer).
destruct(Yfq s ev rec(proj1 Banks))as(sp&_&L&H).
refine(YDs o s t ev rec Fe Gap(Yi3V s t _(proj1 M)Run)_ Banks Buffer).
intros a A;apply(Ydc2 s t bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi M B Run).
change(scratchStart<=w2n a);lia.
Qed.
Lemma Yi3X:Yq8 gc.
Proof. unfold Yq8,YbLb;intros k I;cbn[YJJ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi3Y:complete_pairs gc=true.
Proof. vm_compute;reflexivity. Qed.
End QcLA.
Module Qsr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Import QG Qai Qan Qa9 QU Qgo Qah Qac QY QJ Qjc Qab QbM QbYM Qak QbI1 QhJ QEa.
Import QbYT Q3H QajN Qaj.
Lemma YfE {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yj y=Yj x ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Yd7 y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E H;exact(Yi1 x y _ _ _ _ _ _ _ _ _ _ _ _ H(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.
Theorem Yi3Z input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Yd7 ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Ready Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfE ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y5D input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge Rm Cache Idx Order eq_refl(YB3 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(YfE z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(YfE last1 ef _ _ _ _ _ _ _ _ _ _ _ _ Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(YfE u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(RM2&C2&I2).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPH input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
destruct(YdaB en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as(Rz&Cz).
pose proof(Ydbq en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 I2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz.
apply(YfE last2 last1 _ _ _ _ _ _ _ _ _ _ _ _ Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
apply(YfE u2 last2 _ _ _ _ _ _ _ _ _ _ _ _(Ykd _ _ _ _ Tail2)).
exact(YfE z2 u2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Rz(conj Cz Iz))).
Qed.
End Qsr.
Module QYA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qao QaK Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import Qkg QajV Qkl.
Import SourceSemantics.
Import QcLA Qte QsF QG Qai Qan Qeh Qa9 QU Qgo Qah Qac QY QJ Qjc Qab QgT QjI QbM QbYM Qak QbI1 QhJ QEa.
Import QZ Qaa.
Theorem Yi3a input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->qbb o ev rec ef/\Yl ef ev 112=Yl ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YhJ o ex en ev rec eq_refl Ix)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target)by(exact(YB3 ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Yfxv input ctxt s0 k en z o ev rec v1 sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap RMen target Kp Kaddr Spen SpLo SpRec Ien)as Iz.
pose proof(proj1(YgQC input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(YhJ o z u1 ev rec eq_refl Iz)as I1.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:w2n(ev+n2w 112)%w=w2n ev+112)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ptr:Yl z ev 112=Yl ex ev 112).
{ exact(Y5B input ctxt s0 k en z v1(ev+n2w 112)%w sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen target Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(YhJ o u1 en2 ev rec eq_refl I1)as Ien2.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPH input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yi3W en2 z2 o ev rec v2 bs pl rows n bo arr tx log builder msg fence first RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 Fe Gap Ien2)as Iz2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
split.
2:{ unfold Yl;rewrite(f_equal memory Ft1:memory ef=memory last1),(f_equal memory Ft2:memory last1=memory last2), (f_equal memory(Ykd _ _ _ _ Tail2):memory last2=memory u2).
exact(eq_trans(Ydc2 en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2(ev+n2w 112)%w ltac:(change(w2n Yy)with scratchStart;lia))Ptr). }
apply(YhJ o last1 ef ev rec Ft1).
apply(YhJ o last2 last1 ev rec Ft2).
exact(YhJ o u2 last2 ev rec(Ykd _ _ _ _ Tail2)(YhJ o z2 u2 ev rec eq_refl Iz2)).
Qed.
Theorem Yi3b input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->qbb o ev rec ef.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
exact(proj1(Yi3a input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run)).
Qed.
End QYA.
Module Q0f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qao QaK Qar Qad Qvw Qv2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QRL QbO2 QEJ QlW Qkl Ql7 QAE.
Import SourceSemantics.
Import Qte QG Qai Qan Qeh Qa9 QU Qgo Qah Qac QY QJ Qab QgT QbM QbYM QEa.
Import QYA QXm Qqh Qbs Qae QDd Qod QuM.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma Yi3c:Yq8 ec.
Proof. unfold Yq8,YbLb;intros k I;cbn[YJJ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi3d:complete_pairs ec=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi3e {F}:@YEn F Yjt.
Proof.
apply(YBb Ypy(@Yis F)).
vm_compute;reflexivity.
Qed.
Lemma Yi3f {F}(x y o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->fresh_step x y ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap(hp&stop&HF&G&Hi) (Banks&Buffer&fp0&fp&sp& (Hp&Fp&Sp) &L&H&A&B&C&Al&Af&As0).
pose proof(table_heap_before _ _ _ _ HF)as Hb;unfold Yn in Hb;rewrite Hp in Hb;injection Hb as<-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(Yfq x ev rec(proj1 Banks))as(ptr&_&Lo&Hr).
destruct(YDs o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W&Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(table_heap_after _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(table_heap_span _ _ _ _ HF)as Span;change(w2n Yy)with scratchStart in Span.
unfold YbA;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(table_heap_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.
Import QZ Qaa.
Theorem Yi3g input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yjt)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yjt,ex)=(Some(panSem.Return v),ef) ->rjbL o ev rec ef/\Yl ef ev 112=Yl ex ev 112.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Q:=fun y:state 64 HostMemory.HostMemory=>rjbL o ev rec y/\Yl y ev 112=Yl ex ev 112).
refine(Y4m ex ef v Q Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _).
- intros x y E _ _(H&Slot);split;[exact(rjbL_data o x y ev rec E H)|].
unfold Yl;rewrite(f_equal(@fst _ _)E:memory y=memory x);exact Slot.
- intros x y Fresh(H&Slot);split;[exact(Yi3f x y o ev rec Fe Gap Fresh H)|].
destruct Fresh as(_&_&_&_&Hi).
rewrite<-Slot;unfold Yl;apply Hi.
pose proof Fe as(Base&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached Yjt ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi3a input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(Yqe o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yd1 ex en _ _ eq_refl Idx)Order eq_refl(YB3 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as((W&Buf) &Slot).
split;[|exact Slot].
exact(conj W(conj Buf(Yg9m input ctxt s0 k lower en z ec _ D U P Re Yi3c Yi3d Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Q0f.
Module QKH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qao QaK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QRL.
Import SourceSemantics.
Import QsF QG Qai Qan Qeh Qa9 QU Qgo Qah Qac QY QJ Qab QbM QbYM Qak.
Import QYA Qqh Qbs QDd Qod QaU.
Import Q0f QbD QaF Qbo Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition Yi3h(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,w2n YG<=w2n bs/\Yal bs tx/\ Yam en bs pl rows n bo arr tx log builder msg fence first/\ Yb2 en bs tx/\Ya en(strlit "addr")target/\Yem en bs tx target.
Import QZ.
Definition Yi3i(o:S)ev rec(x:S):=rjbL o ev rec x/\Yl x ev 112=Yl o ev 112.
Lemma Yi3j input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3h(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\Yl z ev 112=Yl x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(Ys8 a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3a input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)as((Bz&Pz) &Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(Yg9m input ctxt s0 k lower en z ec _ D U P Re Yi3c Yi3d Body Logic.I Lz(proj2(proj2 Ien))))).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yis(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct(Yi3g input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q&Slot).
exact(conj Q Slot).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3e en z ex C Body).
Qed.
Lemma Yi3k input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3h(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yi3j input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End QKH.
Module QcLB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU QDd Qao Qgo QEa QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac QY Qab QcL9 QCI Qbd4.
Import Qah Qad Qsr Qai Qan Qa9 Qajq QG QbM.
Import SourceSemantics.
Import extra.
Lemma Yi3l input ctxt s0 k s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yjt s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let P:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in P s ->Yal bs tx ->Ya s(strlit "addr")addr ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) ->P t/\Ydcq t bs tx ret.
Proof.
intros D start Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ydcv s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in*end.
assert(Reach:reached Yjt s(Yh guestFn_ext_code_of)u).
{ change Yjt with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdF7).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ Reach Run Call)as T.
exact(Yi3Z input ctxt s0 k u z val lower bs pl rows n bo arr tx log builder msg fence first addr D(reached_trans _ _ _ _ _ _ Site Reach)U P ltac:(lia)Floor(Yi1 s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl)Order eq_refl(or_introl(conj High Fit))Call).
Qed.
End QcLB.
Module QLK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu QIc Qas QT QU Q0w Qbe Qav Qao Qgo Q8r Qbp QEa QQ Q3X Q8h Q8R Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qab QcL9 Qp6 QCI Qbd4.
Import Qan Qa9 QG QbM.
Import SourceSemantics.
Import extra.
Import QKH QcLB.
Definition YJU(en:S)bs pl rows n bo arr tx log builder msg fence first:=exists key,w2n YG<=w2n bs/\Yal bs tx/\ Yd7 en bs pl rows n bo arr tx log builder msg fence first/\ Ya en(strlit "addr")key/\Yem en bs tx key.
Lemma Yi3m en bs pl rows n bo arr tx log builder msg fence first:YJU en bs pl rows n bo arr tx log builder msg fence first ->Yi3h en.
Proof.
intros(key&Low&Order& (R&_&I) &Rest).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
exact(conj Low(conj Order(conj R(conj I Rest)))).
Qed.
Lemma Yi3n(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:mapped x ->w2n YG<=w2n bs ->Yal bs tx ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Ya x name key ->Yem x bs tx key ->QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->YJU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Floor Order Ix Word Key(vs&Args&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists key;refine(conj Floor(conj Order(conj _(conj eq_refl _)))).
- lazymatch goal with|-Yd7 ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yi1 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end.
- lazymatch goal with|-Yem ?en _ _ _=>exact(YB3 x en _ _ _ Key eq_refl eq_refl eq_refl)end.
Qed.
Definition Yi3o(q:prog 64):=match q with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")|_=>false end.
Example ext_closed:forallb(YaF Yi3o Y4l)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example gate_no_ext:excludes_site Yi3o Y4l YVi=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi3p op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=244 \/op=250) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Ygh mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd7 mid bs pl rows n bo arr tx log builder msg fence first ->YdFI mid ev val ->Ydcq mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(YdFQ op))mid site x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YJU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaT. }
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YVi,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygaa _ _ _ _(proj1(proj2(Ygab op Op)))Mu R Mark)as(-> & ->).
destruct(Ydd2 g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Yo0 mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (Yi1 mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (Ydcr mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YXg mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
rewrite(Ydd5 op Op)in Here;destruct Here as(_& <-).
refine(Yi3n u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
End QLK.
Module QcLC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qab QcL9 QCI Qbd4.
Import QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK.
End QcLC.
Module QcLD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qav Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qab QcL9 QCI Qbd4.
Import QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK.
Import QcLC QAR Qly QbS6.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=Yhu op) |_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(Yhu op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Definition Yi3q op(q:prog 64):=match q with|panLang.Call _ f _=>bool_decide(f=strlit "calculate_delegation_cost") |panLang.DecCall _ _ f args _=>bool_decide(f=strlit "calculate_delegation_cost") &&negb(priced_arg op args) |_=>false end.
Example price_shapes op:(op=244 \/op=250) ->forallb(YaF(Yi3q op)outside_price)(functions guestAst)=true/\ excludes_site(Yi3q op)outside_price(Ydw(Yh(YfX op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End QcLD.
Module Qpx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qao QeY QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qjy Qab QcL9 QCI Qbd4.
Import Qan Qa9 QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK.
Import QcLC QbS6.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=Yhu op) |_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(Yhu op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Import QcLD Qb9 QbM.
Lemma YJg f:YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost".
Proof.
intros M A B;apply Ym0 in M;cbn[Yia map List.In]in M.
destruct M as[<-|[<-|[<-|[<-|[]]]]];auto;contradiction.
Qed.
Definition YfJ(a:S)bs pl rows n bo arr tx log builder msg fence first:=w2n YG<=w2n bs/\Yal bs tx/\YeZ a bs pl rows n bo arr tx log builder msg fence first.
End Qpx.
Module QcLE.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc QLN QbZ5 QbZQ QbY6 QbY5 QbYJ QbiA Qbi9 QbiB QdA QJD QZ QT Qan QaF QfB QaG QcL7 QQ Qa9 Qbz Qac Qai QJ QY QN Qdf SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yi3r input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yko s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) ->Yl t msg 32=Yl s msg 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res Run.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(proj1(Ygo0 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal _ Run)).
intros h site f args x body ls rt v z Hit Eq Name At Here Hx Rx En Call Bound.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YgPQ s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
pose proof(Ygny input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top&_&_&Words).
pose proof(YgPU s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(Ph:Yn h hp)by(unfold Yn;rewrite G;exact Ptr).
destruct(YgT0 input ctxt initial k h x z hp ev tx msg site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post&Keep).
exact(conj Post(Yho s x z tx msg Rx Keep)).
- destruct(Yi3O input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Res(fun h' mid H E Path=>Y2o input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(_&Cov&Cells).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSP s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post&Keep&_).
exact(conj Post(Yho s x z tx msg Rx Keep)).
Qed.
End QcLE.
Module QcLF.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC Qb0 Qbh Qbu QaK QaQ Qau QaT Qae Q2Y.
Open Scope N_scope.
Lemma Yi3s {F}(s:state 64 F)ev old msg left right:Ybh s ev old ->Ybh s ev msg ->List.Forall2(YaV s old)message_access_rows left ->List.Forall2(YaV s msg)message_access_rows right ->List.Forall2(YaV s msg)message_access_rows left.
Proof.
intros(A&B)(C&D)X Y.
assert(E:forall spec,List.In spec message_access_rows ->Y8(memory s)old(record_offset spec)=Y8(memory s)msg(record_offset spec)).
{ intros spec[<-|[<-|[]]];[exact(eq_trans(eq_sym A)C)|exact(eq_trans(eq_sym B)D)]. }
revert right Y E;induction X as[|spec item rest items H T IH];intros right Y E;[constructor|].
inversion Y as[|spec' other rest' others K U];subst.
destruct H as(P&Width&Stride).
pose proof(proj1 K)as V.
assert(Same:Yq item=Yq other).
{ rewrite<-(YeHW _ _ _ _ P),<-(YeHW _ _ _ _ V);exact(E spec(or_introl eq_refl)). }
constructor.
- split;[now rewrite Same|exact(conj Width Stride)].
- exact(IH _ U(fun a I=>E a(or_intror I))).
Qed.
Lemma Yi3t {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first old f low owns:Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev old ->Ybh s ev msg ->Y7 s bs tx old f low owns ->Y7 s bs tx msg fence first owns.
Proof.
intros(hp&_&_&warm&Ptr&_&_&_&Lower&Middle&Upper&End&_&_&_&_&W&_)Old New(h&os&fs&ws&H&A&Max&Fit&_&_&_&_&Bs&Ts&O&R&V&Rest).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
exists h,os,fs,ws.
refine(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj Bs(conj Ts(conj O(conj R(conj _ Rest))))))))))))).
exact(Yi3s s ev old msg ws warm Old New V W).
Qed.
End QcLF.
Module QcLG.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdA Qb0 QZ QdU QaF Qah QgZ Qpx QQ Qbz Qac Qai QJ QcLE QcLF Qma QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi3u {F}(s:state 64 F)ev(msg:word 64):= (forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->w2n data<scratchStart ->w2n msg+176<=w2n data) /\ (forall b len,YeO s ev b len ->w2n msg+176<=w2n b).
Theorem Yi3v input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfJ s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YcC bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YuX s ev rec ->Yi3u s ev msg ->Yl t msg 32=Yl s msg 32.
Proof.
intros D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(root&stack&tail&l&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (Nest& (X& (owns&R&Own) &Obs) & (Startup&_&Access&Old) &_) &_& (R0&Reads&Fields&Linked) &_&Res&_) (LogFloor&PacketFloor).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yi3t s ev bs pl rows n bo arr tx log builder msg fence first old f low)as Change.
  destruct(YaL _ _ _ Nest)as((Fe&Gap&_) &_).
assert(Active:xinv ev rec[]l s).
{ destruct X as(Stack& (Packet&_) &Bank&Header).
refine(conj Stack(conj(conj Packet(conj _ _))(conj Bank Header))).
- intros p r Bad;inversion Bad.
- intros tab stride Htab Hstride Small p r base len Bad;inversion Bad. }
refine(Yi3r input ctxt s0 k Yz s s t rec[]ev rec[]l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P(path_mapped _ _ _ _ M Site) (reached_root _ _)Fetch _ Target Order Floor ltac:(rewrite Run;exact Time) (conj Tables(conj Reads(conj Fields Linked)))Journal _ Run).
- refine(conj(single_frame ev rec Fe Gap)(conj(conj Active(conj _ Obs))(conj(conj Startup(conj Tables(conj Access Links)))Handles))).
exists owns;split;[exact(Change owns Tables Old Links R)|].
intros p r In base len Rel.
destruct In as[Eq|Bad];[injection Eq as<- <-|inversion Bad].
exact(conj(proj1(Own ev rec(or_introl eq_refl)base len Rel))(PacketFloor base len Rel)).
- intros h data cap Slot Data Size Limit Low.
destruct(Res h data cap Slot Data Size Limit Low)as(_&other&Ro&Saved).
split;[exact(LogFloor h data Slot Data Low)|].
exists other;exact(conj(Change other Tables Old Links Ro)Saved).
Qed.
End QcLG.
Module QcLH.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBJ Qbg QaW QG Qaf QJ QQ QT QN Qay Qaw Qah QaK Qdf Qa9 Qf7 Qac QY Qab QbZA QbfG QdA QlC Qzm QEd QU QaF Qby Qez Qag QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YYc input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d body en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yal bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) /\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)).
Proof.
intros D start Site Later R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof R as(h&old&fresh&warm&_&_&Limit&Positive&Tlo&Fence&Msg&Bound&B&T&_).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&Q&Visit&From).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
destruct(YA3 input ctxt s0 k st _ en bs tx D Visit Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) & (Fixed&CK)).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yai _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(Yzz start st M(Qaw.Yac _ _ _ D)Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
destruct(Yk1 input ctxt s0 k d _ en D Site Later)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(YlH bs ltac:(lia)).
split;[split;lia|]. split;[exact K|]. split;[lia|]. split;[exact High|].
rewrite(proj2(Yai _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
Theorem Yi3w input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Yct bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YYc input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Yos tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
destruct(YgSW en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)as(New&Index&Floor&All&High&_).
exact(conj(conj New(conj Index(conj Floor All)))High).
- destruct(YggP en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)as(New&Index&Floor&All&_&High&_).
exact(conj(conj New(conj Index(conj Floor All)))High).
Qed.
End QcLH.
Module QcLI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbZJ QgL QEj QT QcLH QaF QQ QJ QbMT QN Qat Qdf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem Yi3x input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first ca ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_destroy_storage)en ->mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Ycj en bs tx msg fence first ca ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->evaluate(Yh guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ Ycj t bs tx msg fence first ca/\YNd en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YC msg 176 a ->memory t a=memory en a).
Proof.
intros D start Site Path M(R&Ix&Order&Links)Key J Run.
destruct(YYc input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(SK&K&Before&After&Cap).
pose proof(YgSq en t bs pl rows n bo arr tx log builder msg fence first ret M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y6A en t bs pl rows n bo arr tx log builder msg fence first ret M R Ix Order Links SK K Before After J Cap Run)as(T&I&F&A&High&Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yci en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End QcLI.
Module QSp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QjI QeF Qbw QaD QT QU Qod QaF Qao QQM QbFB QEJ Qbo Qah QbO2 QRL Qkg Qte Qqh QsF QQ QbM Qbd Q9a QQf Qdc Qac Qai Qaf Qaq QRr QJ QbD QgT Qab Qbk QhJ QnN QY QaK QN Qkl QtL QrE QG QaT Qak Qaiu QajT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YHx {F} initial(s:state 64 F)tx key:=account_key_phase initial s tx key \/Yfr s tx 8 20 key.
Lemma readable_frame {F} phase(s t:state 64 F)tx key:Yj t=Yj s ->YHx phase s tx key ->YHx phase t tx key.
Proof.
intros E[A|B];[left;exact(account_key_phase_frame phase s t tx key E A)|right;exact(YoN s t tx 8 20 key E B)].
Qed.
Theorem Yi3y {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->YHx phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->R t/\(phase=true ->YHx false t tx key).
Proof.
intros R Tables[Old|Res]M K Run.
- destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key Tables Old M K Run)as(Rt&Next).
split;[exact Rt|intro E;left;exact(Next E)].
- destruct(Yg7c s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M Tables Res K Run)as(Rt&Next).
split;[exact Rt|intro E;right;exact Next].
Qed.
Theorem Yi3z input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account_optional)en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YHx true en tx target ->Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")(YnI(Yh guestFn_get_account_optional))en result rv eq_refl Run)as(after&Mark&Tail).
pose proof(Yi3y true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(Yda9 en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Ydbx en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")YxW)by(unfold YxW;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en(YnI(Yh guestFn_get_account_optional))after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yzc _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yi3y false m z bs pl rows n bo arr tx log builder msg fence first target Rm(readable_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(Yda9 m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Ydbx m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yj m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya8 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YfYL input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite<-H1;change(memory(Yj result)addr=memory(Yj after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
Theorem YKd input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall key,YHx true s tx key ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Cs.
destruct(Yd7y input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YwS in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If Yro YgN panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YwS;exact(reached_root _ _)).
destruct(YLE _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yeb _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(QY.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(Yi3z input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
Theorem Yi40 input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,YHx true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)by(intros a A;exact(YKd input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yt1 en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMB en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YDs o en z ev rec Fe Gap Gk High Bs Ps).
Qed.
Definition Y8L(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,Yam en bs pl rows n bo arr tx log builder msg fence first/\YHx true en tx key/\Ya en(strlit "addr")key.
  Lemma Yi41 input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z/\ Y8L(set_locals ls(dec_clock x))) ->YcR root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqe o x _ ev rec eq_refl Ix).
destruct(Yfq _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi40 input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma Yi42 input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8L(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ys8 a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "get_account")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\Y8L(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(Ys8 a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Yi41 input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(Yg9m input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)Yg9k Yg9l Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QSp.
Module QDt.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QjI QgL QFl Qb3 QT QU Qan Quh QbM Qai QJ Qaj QY QN Qdf QG Qae Qm2 QdA QSS Qbf6 QTy Qbs Qab QQ QcLH QwQ QaF Qez QSp QbG QaC QbC Qcy Qaj4 Qau Qa0 QaT QaL Qbh QcN QaK QR0 Qeh.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yi43 input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->YcG bs ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
refine(YNW input ctxt initial k getter s s t ret Tables D Site(reached_root _ _)I _ _ _ _ Call).
- intros u w Frame L.
exact(Yef u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Indexes&Ord&Links)F.
exact(Ysm u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F).
- intros en last rv At Fr Ad L Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(YftY input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca D(reached_trans _ _ _ _ _ _ Site At)U P ltac:(lia)L Floor(Ad ca Addr)Key Opt).
Qed.
Lemma Yi44 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb2 s bs tx ->w2n key+27<=w2n bs+80 ->Ydae true s tx key.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbC;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaV s base)specs items ->List.In spec specs ->Yao s base(record_offset spec)(Yq q) ->YaR s hp q ->Yau q=20 ->Y93 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybq s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya9 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem Yi45 input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Yct bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Sp Floor Call Time.
assert(Phase:YHx true s tx ca).
{ pose proof(proj1(proj2 I))as Reads.
destruct(Yxg bs tx msg fence first s ca K Reads)as[[Low|High]|[Res _]].
- left;right;exact(Yi44 s bs pl rows n bo arr tx log builder msg fence first ca(proj1 I)Reads Low).
- left;left;exact(conj(proj1 Reads)High).
- right;exact Res. }
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z).
{ intros g z val At E Arg Get.
pose proof(Yef s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct K as[Sep|Created].
- exact(conj(Yi43 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))(or_introl Sep)).
- pose proof(Yci s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Created)as Kg.
destruct(Y1f input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Kg Floor Get ltac:(lia))as(New&Keep&_).
exact(conj New(or_intror(Yci g z _ _ _ _ _ _ Keep Kg))). }
unshelve epose proof(Ygg0 s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz).
pose proof(Ysm z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yci z u _ _ _ _ _ _(fun X H=>proj1(Yxh z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Yi3w input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as(Final&High).
split;[exact(Yef last t _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx End)(f_equal memaddrs End)(f_equal be End)Final)|].
intros a H Fit.
rewrite(f_equal memory End:memory t=memory last),High by exact H.
rewrite(fresh_high _ _ _ _ Fresh a H),<-(f_equal memory E:memory g=memory s).
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
exact(YKd input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Visit) (proj1(Yef s g _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I))ca(readable_frame true s g tx ca E Phase)Arg ltac:(rewrite(f_equal globals E:globals g=globals s);exact Sp)Fit H U P Get ltac:(lia)).
Qed.
End QDt.
Module QcLJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QbLa QbMG QbMh QQ Qbb Qab Qaf QJ QaK QY QN.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation set_account:= (Yh guestFn_set_account).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Local Abbreviation Yve:= (Yh guestFn_sk_make).
Import SourceSemantics.
Import QbMj QsE Qez Qag Qa7 QbLP Qaw QG.
Local Opaque evaluate guestAst Yi.
Definition Yi46 {F}(en:state 64 F)(R:state 64 F->Prop)log:Prop:=FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ (forall u,reached commit en journal_set u ->R u) /\ (forall u,reached commit en clear_storage u ->R u/\(forall z,reached clear_storage u table_set z ->R z) /\ (forall z,reached clear_storage u journal_del z ->R z)).
Example commit_journal_stable:keeps_key(strlit "journal")Ydx commit=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi47 input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start commit en ->let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in Yi46 en R log ->Yfu5 en R bs log.
Proof.
intros D start M Visit R(J&Writes&Clear).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Ce.
assert(Binding:forall body u,(body=journal_set \/body=journal_del) ->reached commit en body u ->Yfu1 u log).
{ intros body u Kind At.
destruct(Yfi0 start u body M(Qaw.Yac _ _ _ D)Kind(reached_trans _ _ _ _ _ _ Visit At))as(hp&buf&_&_&_&_&Cap).
split;[|exact Cap].
rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Ce commit_journal_stable At));exact J. }
split.
- intros u At;exact(conj(Writes u At)(Binding _ _(or_introl eq_refl)At)).
- intros u At;destruct(Clear u At)as(Ru&Setters&Deletes).
refine(conj Ru(conj Setters(conj _ _))).
+intros z Key.
destruct Ru as(h&old&fresh&warm&_&_&_&_&_&_&_&_&BG&_).
exact(Yfq1 input ctxt s0 k u bs D(reached_trans _ _ _ _ _ _ Visit At)BG _ z Key).
+intros z Del;exact(conj(Deletes z Del)(Binding _ _(or_intror eq_refl)(reached_trans _ _ _ _ _ _ At Del))).
Qed.
End QcLJ.
Module QcLK.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbLP QsE Qbg QaW Qag QG Qaf QJ QQ QT QN QY Qay QaE Qez QaK.
Open Scope N_scope.
Local Opaque evaluate.
Import QcLJ QBJ Qf7 QbMj QbLa QNX Qac Qab.
Local Opaque Yi guestAst.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Example write_after_init:Yfu Yea ProofBatch0087.QsE.Y3O ProofBatch0087.QsE.Yfhz journal_set=false.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi48 input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start commit en -> (body=journal_set \/body=clear_storage) ->reached commit en body u ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yam u bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n(YD bs)+64<=w2n tx.
Proof.
intros D start Root Kind Visit J(hp&old&fresh&warm&_&_&Limit&Positive&TF&FM&MF&End&B&T&_).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:Yfu Yea ProofBatch0087.QsE.Y3O ProofBatch0087.QsE.Yfhz body=false).
{ destruct Kind as[->| ->];[exact write_after_init|exact destroy_requires_initialization]. }
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good Bad(reached_trans _ _ _ _ _ _ Root Visit))as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YA3 input ctxt s0 k st _ u bs tx D Init Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) &_).
pose proof(Yai _ _ JK _ _ _ _(YJ _ _ C _ _ Init)Stable Path)as FromInit.
pose proof(Yai _ _ JK _ _ _ _(YJ _ _ C _ _ Root)commit_journal_stable Visit)as FromCommit.
rewrite<-(proj2 FromCommit),(proj2 FromInit),Name in J;injection J as<-.
pose proof(YlH bs ltac:(lia));lia.
Qed.
Theorem Yi49 input ctxt s0 k en t bs pl rows n bo arr tx log builder msg fence first ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start commit en ->Yi46 en(fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first)log ->scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros D start M Visit L High Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
destruct(Yi47 input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D M Visit L)as(Journal&Clear).
refine(Y13 en t(fun st=>memory st a=memory en a)ret Map Run _ _ _ eq_refl).
- intros u v Frame Old;exact(eq_trans(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)Frame)Old).
- intros u v _ Same _ _ Old;rewrite(f_equal fst Same:memory v=memory u);exact Old.
- intros body u v val Kind At Eval Old;rewrite<-Old.
assert(Tables:Yam u bs pl rows n bo arr tx log builder msg fence first).
{ destruct Kind as[->| ->];[exact(proj1(Journal u At))|exact(proj1(Clear u At))]. }
destruct(Yi48 input ctxt s0 k en body u bs pl rows n bo arr tx log builder msg fence first D Visit Kind At(proj1 L)Tables)as(Before&After&Buffer).
destruct Kind as[->| ->].
+destruct(Journal u At)as(_&Log&Cap).
exact(Yfqb en u v bs pl rows n bo arr tx log builder msg fence first val a Map Tables Before After Log Cap At Eval High).
+exact(Yfu4 u v bs pl rows n bo arr tx log builder msg fence first val a(path_mapped _ _ _ _ Map At)(Clear u At)Before After Buffer High Eval).
Qed.
End QcLK.
Module QcLL.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QkC Qcj QfT Qav QJ QlJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QRt QT.
Definition Yi4A(p:prog 64):=match p with|DecCall k One f[Var Local addr]_=>bool_decide(k=strlit "a") &&bool_decide(f=strlit "get_account") &&bool_decide(addr=strlit "addr") |_=>false end.
Example nonce_heap_checks:forallb(YaF Yi4A QkC.writer_family)(functions guestAst)=true/\ forallb(YaF Yi4A YjX)(functions guestAst)=true/\ excludes_site Yi4A YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi4B {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_increment_nonce)s ->YgH s.
Proof.
intros M Base Hit.
destruct nonce_heap_checks as(Writers&Init&First).
exact(Ydb2 start s Yi4A(Yh guestFn_increment_nonce)M Base Writers Init eq_refl eq_refl First eq_refl Hit).
Qed.
End QcLL.
Module QcLM.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbr QT Qa2 QMm Qda QQ QhN QEv QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Example is_account_alive_frame_globals:call_global_check(strlit "ev")(enabled(YGB(strlit "ev")))(Yh guestFn_is_account_alive)=true/\ call_global_check(strlit "cur_cont")(enabled(YGB(strlit "cur_cont")))(Yh guestFn_is_account_alive)=true/\ call_global_check(strlit "evm_empty")(enabled(YGB(strlit "evm_empty")))(Yh guestFn_is_account_alive)=true/\ call_global_check(strlit "frame_mem_ptr")(enabled(YGB(strlit "frame_mem_ptr")))(Yh guestFn_is_account_alive)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_optional_scratch_check:arena_check YdcG(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yi4C {F}(s t:state 64 F)sp v:mapped s ->YmF sp(globals s) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->YmF sp(globals t).
Proof.
intros M Sp Run.
pose proof(Ypm YqW(@YsZ(YmF sp)F) (@YDq(YmF sp)(YWb sp)F)YdcF YdcD(YdcE sp))as Env.
exact(Ypr _(YWb sp)_ Env _ get_account_optional_scratch_check s t _ M Sp Run Logic.I).
Qed.
Theorem Y77 {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_is_account_alive,s)=(r,t) ->forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct is_account_alive_frame_globals as(G1&G2&G3&G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbN _ _(@YnJ F _)_ G1 s t r C Run).
- exact(YbN _ _(@YnJ F _)_ G2 s t r C Run).
- exact(YbN _ _(@YnJ F _)_ G3 s t r C Run).
- exact(YbN _ _(@YnJ F _)_ G4 s t r C Run).
Qed.
End QcLM.
Module QcLN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLM Ql7 Qbc QT QAE Qv2 QU Qod QaF Qao QbFB QEJ Qvw Qbo Qah QbO2 QRL Qkg Qte Qqh QsF QQ QbM Qbd Qac Qai Qaq QJ QbD QY Q3H QaK QN Qb9o Qkl QG Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem Yi4D input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YTo en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4C x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfYM input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y77 en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y77 en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y77 en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y77 en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(Yqe o last _ ev rec eq_refl(YDs o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma Yi4E:Yq8(Yh guestFn_is_account_alive).
Proof. unfold Yq8,YbLb;intros k I;cbn[YJJ map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma Yi4F:complete_pairs(Yh guestFn_is_account_alive)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi4G input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls(dec_clock x)) /\lower<=clock z/\ ga_rt(set_locals ls(dec_clock x))) ->YcR root start'(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqe o x _ ev rec eq_refl Ix).
destruct(Yfq _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi4D input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma Yi4H input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YcR(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ys8 a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->QJ.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->reached QG.entry_call start(Yh guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(Ys8 a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' &Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' &_&Look' &_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))). }
pose proof(Yi4G input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz&Pz).
exact(conj Bz(conj Pz(Yg9m input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)Yi4E Yi4F Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End QcLN.
Module QcLO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT Qod Qao Qbo Qte QQ QbM Qac Qai Qaq QJ Qab QY QN Qkl QG QaT Qak.
Import QSp QsF Qkg QaF SiteTracker QfM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YVk root(h:S)f(Seed:S->Prop):=forall site args x p ls rt,YN site f args ->lreach root h site x ->QJ.entry_call x f args p ls rt ->Seed(set_locals ls(dec_clock x)).
Lemma Yi4I input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->YVk(before_mark mark body)h(strlit "get_account")Y8L ->YhW(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqe o x _ ev rec eq_refl Ix).
destruct(Yfq _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi40 input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcLO.
Module QAO.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QT Qa2 QQM QEJ QQ QfO QcDS QhN Qaf QJ Qfn QEv QN Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Example nonce_keys_check:List.forallb(fun k=>call_global_check k(enabled(YGB k))nonce_copy_tail)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example nonce_evm_check:evm_free YeY nonce_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi4J {F}(s t:state 64 F)sp v:mapped s ->YmF sp(globals s) ->evaluate(nonce_body,s)=(Some(panSem.Return v),t) ->forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Sp Run k In.
assert(Shape:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail)by reflexivity.
rewrite Shape in Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 M)Fn Lookup)as ->.
rewrite(f_equal globals Frame:globals t=globals last).
pose proof nonce_keys_check as All;rewrite List.forallb_forall in All.
rewrite(YbN _ _(@YnJ F k)nonce_copy_tail(All k In)_ _ _(YJ _ _(proj1 M)_ _ Post)Tail).
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:try solve[apply(Yt1(set_locals ls(dec_clock s))mid _(proj1 M)Get);auto 5].
change(YmF sp(globals s))in Sp.
unfold YmF,scratch_key in Sp;rewrite Sp;exact(YMB(set_locals ls(dec_clock s))mid sp value M Sp Get).
Qed.
End QAO.
Module QcLP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QDt Qdf QdA QU Qan QcLK QcLJ QcLL Qcj QT QcLO QAO Qaw QaF Qao Qah QbO2 Qg0 Qkg Qte QsF QQ QbM QfO QcDS Qac QSp Qai Qaq QJ QgT Qab QfM QY QaK QN Qkl SiteTracker QG Qae Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Definition Yi4K(s:S):=forall en,reached nonce_body s(Yh guestFn_modify_state_commit)en ->exists bs pl rows n bo arr tx log builder msg fence first,Yi46 en(fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first)log.
Definition Yi4L(s:S):=exists bs pl rows n bo arr tx log builder msg fence first addr,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ Ya s(strlit "addr")addr/\Yct bs tx msg fence first s addr/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs.
Definition Yi4M(s:S):=Yi4K s \/Yi4L s.
Definition Yi4N(s:S):=(Y8L s/\Yi4K s) \/Yi4L s.
Theorem Yi4O input ctxt s0 k(d s t o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d nonce_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Yi4N s ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I.
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&Tables&Addr&Key&J&Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yfq s ev rec(proj1(proj1 I)))as(sp&Sp&Bound&Cap).
destruct(Yi45 input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_&High).
refine(YDs o s t ev rec Fr Gap(Yi4J s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
intros a Hi;exact(High a ltac:(lia)ltac:(lia)). }
destruct Seed as((bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Phase&Addr) &Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yac _ _ _ D)as Base.
pose proof(Yi4B start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yfq s ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
refine(YDs o s t ev rec Fr Gap(Yi4J s t sp ret Ms Sp Run)_(proj1 I)(proj2 I)).
set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
refine(Yhi9 s t ret(fun x=>H x/\YgH x)H Ms(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yj v) /\YgH(Yj v));rewrite E;exact A.
- intros u v E A;change(H(Yj v));rewrite E;exact A.
- intros en last v At Frame Arg(Old&Heap)Get.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+intros a Hi;rewrite<-(Old a Hi).
exact(YKd input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first D Root(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key(readable_frame true s en tx key Frame Phase)(Arg key Addr)ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+exact(Yw8 QG.entry_call start 0(proj1 Map)Base(Ywo start Map Base)(Yh guestFn_get_account,en)Root eq_refl _ _ Get Logic.I(N.le_0_l _)Heap).
- intros pre At(_&hp&Ptr&_&Hi&Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old&h&Ptr&Lo&_) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+unfold Yn in Before;rewrite Ptr in Before;injection Before as<-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old&_)Edit a Hi.
destruct(Sites en At)as(b&p&r&count&out&ar&tr&l&bu&m&f&fst&Layout).
rewrite<-(Old a Hi).
exact(Yi49 input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map(reached_trans _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.
Lemma Yi4P input ctxt s0 k lower(a u h o:S)ev rec body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->YVk(body)h(strlit "increment_nonce")Yi4N ->YhW(body)h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd At)(YPs x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya8 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4O input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yqe o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
End QcLP.
Module QcLQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfB QbfV QlV QZ QT QU QaZ Qaf QJ Qab QY QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi4Q(s:S)ca body(u v:S):Prop:=reached YgM s body u/\Ya u(strlit "addr")ca/\ exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).
Definition Yi4R(s:S)ca z:Prop:=exists a b c d e f,Yj a=Yj s/\Yi4Q s ca(Yh guestFn_destroy_storage)a b/\ Yj c=Yj b/\Yi4Q s ca(Yh guestFn_mark_account_created)c d/\ Yj e=Yj d/\Yi4Q s ca(Yh guestFn_increment_nonce)e f/\ Yj z=Yj f.
Theorem Yi4S(s z:S)m ca:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yl s m 32=panSem.Word ca ->evaluate(YgM,s)=(None,z) ->Yi4R s ca z.
Proof.
intros C M K Cell Prefix.
assert(Site:reached YgM s YggF s).
{ eapply reached_child;[apply reached_root|].
unfold YgM;cbn[Yh guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>exact(branch_run g a b s(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end. }
rewrite evaluate_eqn in Prefix;cbn[YgM Yh guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix.
destruct(Yggz s z m ca C M Cell Prefix)as(x&fin&At&Eq&Target&Writes&Out).
pose proof(reached_trans _ _ _ _ _ _ Site At)as W.
destruct(Ya2 _ _ _ _ Writes)as(y&Delete&More).
destruct(Ya2 _ _ _ _ More)as(w&Mark&Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(Ygh0 x y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca(YJ _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(Ygh0 y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca(YJ _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c&d&v' &Q&D&Adr&Mk&E&Tw).
destruct(Ygh0 w fin(strlit "increment_nonce")(strlit "addr")(Yh guestFn_increment_nonce)ca(YJ _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e&f&v'' &R&F&Arg&Inc&G&_).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(reached_trans _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End QcLQ.
Module QcLR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QBC Qk9 Qql QZ QT QkX Qaw QaF Qaa Qao Qbo Qah Qkg Qqh QQ QfO Qax Qac Qai Qgv Qaq QJ QfM QY QN Qkl SiteTracker QG QdS Qn2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi4T input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhW(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxf _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMX start a Yz lower site' x args Map(Qaw.Yac _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKJ(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSt(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YX6(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
split.
- refine(YfxI x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia)Cap Gm _(proj1 Ix)).
intros addr A;apply Outside;unfold Yye;lia.
- apply(Yjs x z ev);[| |exact(proj2 Ix)].
+change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+intros i I;unfold YnG in I;unfold Yl;apply Outside;unfold Yye;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcLR.
Module QcLS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import Qblu QZ QT Qpl QU Qaa Qao QaI Qb9 QVd Qbn QbO1 Qkg Qte QQ QuM Qac Q3F Qaq QbD Qaj QlW QCf QN Qak QaA Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Definition qroom {F}(o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yi5 x ev.
Lemma Yi4U {F}(o x z:state 64 F)ev rec:Yx z=Yx x ->qroom o ev rec x ->qroom o ev rec z.
Proof.
intros D(Ix&Fit);split;[exact(Yqe o x z ev rec D Ix)|].
refine(Y1y x z ev Fit _);intros;unfold Yl;now rewrite(f_equal fst D:memory z=memory x).
Qed.
Lemma Yi4V {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "charge_state_gas")args ->YcR root start(qroom o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At(Ix&Fit)Enter Body Fl.
split;[exact(Yfxi root start o ev rec site args M Fe Gap Here x p ls rt r z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YfxS(set_locals ls(dec_clock x))z ev _ YbOU r(proj1 Mx)Ev Fe(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
refine(Y1y x z ev Fit _).
intros i[-> | ->];apply Kp;right;right;[exists 16|exists 232];cbn;tauto.
Qed.
Lemma Yi4W {F}(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->qroom o ev rec z.
Proof.
intros Mx Fe Gap(Ix&Fit)Run Flow.
split;[exact(Yfxj x z o ev rec r Mx Fe Gap Ix Run Flow)|].
destruct Ix as((Sx&Ox) &Bx).
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEn F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBb _(Yn2 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbM _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9F entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(Y1y x(set_locals(locals x)u)ev Fit _).
intros i I;apply Keep;intros j J Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
Qed.
Lemma Yi4X {F}(x z o:state 64 F)ev rec a e r:Ywn[64;72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaZ r ->qroom o ev rec z.
Proof.
intros Sq Fe Gap(Ix&Fit)Run Flow.
split;[exact(Yfxk x z o ev rec a e r Sq Fe Gap Ix Run Flow)|].
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(Y1y x z ev Fit _).
intros j J;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)));intro Eq.
apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;intuition lia.
Qed.
End QcLS.
Module QcLT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qcx QjP QT Qky Q5e QcLO QcLR QAO QcLP Qxy QaF Qao Qbo Qah QCS Qkg Qte QsF QQ QfO Qac Qai Qaq QJ QfM QY QN SiteTracker QG QSE Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yto Yc4).
Definition YUY f:=YRq f||bool_decide(f=strlit "child_message").
Example tail_covered:create_checked YUY prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi4Y input ctxt s0 k lower(a u h o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yc4 h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->YVk prefix h(strlit "increment_nonce")Yi4N ->YhW prefix h(qbb o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u h x z Yto Yc4 site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4O input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yqe o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Import QbW.
Definition tail_active(h:S):=exists ev rec,YaB h ev rec.
Definition tail_sites(o:S)ev rec(h:S):=YVk prefix h(strlit "increment_nonce")Yi4N/\ forall w last ex,tail_active h ->reached Yc4 h Yit w ->qbb o ev rec w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Lemma Yi4Z input ctxt s0 k lower(a u h last o:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yc4 h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->tail_sites o ev rec h ->qbb o ev rec h ->evaluate(Yc4,h)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap(Seed&Launch)I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
assert(W:YhyD o ev rec prefix h YUY).
{ intros site f args Name Here;unfold YUY,YRq in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4Y input ctxt s0 k lower a u h o ev rec site args D U P Root Rd DRun Cut M Fe Gap Here Seed).
- exact(Yi4T input ctxt s0 k lower a u h o ev rec Yto Yc4 site args D U P Root Rd DRun Cut Fe Gap Here). }
destruct(YEL _ _ _ sc_cut Yc4 h h last _ ex(reached_root Yc4 h)Run)as[Pre|(w&lst&Path&Site&Bind)].
{ exact(YhyE h last o ev rec _ _ YUY tail_covered M Fe Gap W I Pre eq_refl). }
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YhyE h pre o ev rec _ None YUY tail_covered M Fe Gap W I Exec Logic.I)as Ipre.
pose proof(Yqe o pre w ev rec(eq_sym Data)Ipre)as Iw.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Sc&Ret)|(_&Sc)].
- exfalso;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;discriminate Ret.
- exact(YhJ o lst last ev rec Exit(Launch w lst ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 I))))(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Iw Sc)).
Qed.
End QcLT.
Module QcLU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QjI Qjc QbYM Qas QT QU QbI1 Qan Qao Qah Qgo Qkg Qte QEa QQ QbM Qa9 Qac Qai QJ Qeh QgT QY QajV QaK QN Qkl QG Qak Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Theorem Yi4a input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YhJ o ex en ev rec eq_refl Ix)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target)by(exact(YB3 ex en _ _ _ Target eq_refl eq_refl eq_refl)).
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y5B input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
pose proof(proj1(YgQC input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as RMz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPH input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ydc2 en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
Theorem Yi4b input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr Above.
exact(Yi4a input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run addr ltac:(lia)).
Qed.
End QcLU.
Module QcLV.
Import Qkl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qblu QXm Qas QZ QT QU QDd QcLU Qan Qaa Qao Qah Qgo QRL Qte QYA Q0f Qqh QEa QQ QbM Qa9 Qac Qai QJ Qeh QgT QCf QY QaK QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition has_room {F}(o:state 64 F)ev rec(x:state 64 F):=rjbL o ev rec x/\Yi5 x ev.
Lemma Yi4c {F}(x z:state 64 F)ev:YH ev ->Yi5 x ev -> (forall a,w2n ev<=w2n a ->memory z a=memory x a) ->Yi5 z ev.
Proof.
intros(L&H&_)Fit K.
change scratchEnd with 2965299200 in H.
apply(Y1y x z ev Fit);intros i I;unfold Yl;apply K.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yi4d input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yjt)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yjt,ex)=(Some(panSem.Return v),ef) ->forall q,w2n rec<=w2n q ->memory ef q=memory ex q.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q Above.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
refine(proj2(Y4m ex ef v(fun y=>rjbL o ev rec y/\memory y q=memory ex q)Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E _ _(Bx&Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx);split;[exact(Yi3f x y o ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop&HF&G&Hi).
rewrite<-Fx;apply Hi.
destruct(Yfq x ev rec(proj1(proj1 Bx)))as(sp&_&Lo&Bound);lia. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached Yjt ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi3b input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(Yqe o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yd1 ex en _ _ eq_refl Idx)Order eq_refl(YB3 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{
exact(Yi4a input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(Yqe o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yd1 ex en _ _ eq_refl Idx)Order eq_refl(YB3 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body q Above). }
exact(conj W(conj Buf(Yg9m input ctxt s0 k lower en z ec _ D U P Re Yi3c Yi3d Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
Theorem Yi4e input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yjt)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yjt,ex)=(Some(panSem.Return v),ef) ->Yi5 ex ev ->Yi5 ef ev.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run Fits.
apply(Yi4c ex ef ev Fe Fits).
intros q Above.
exact(Yi4d input ctxt s0 k ex ef v lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge Fe Gap Ix RM Idx Order Addr Target Run q ltac:(lia)).
Qed.
End QcLV.
Module QcLW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qao Qaa QCf QZ QcLV Qkg Qte Qaj QcLS.
Import Parameters SourceSemantics.
Open Scope N_scope.
  Definition parent_watch {F}(origin:option(state 64 F))(x:state 64 F)ev:=match origin with|None=>Yi5 x ev|Some s=>Yl x ev 112=Yl s ev 112 end.
Definition Yi4f {F}(origin:option(state 64 F))(o:state 64 F)ev rec x:=qbb o ev rec x/\parent_watch origin x ev.
Lemma Yi4g {F} origin(x z:state 64 F)ev:YH ev ->parent_watch origin x ev -> (forall a,w2n ev<=w2n a ->memory z a=memory x a) ->parent_watch origin z ev.
Proof.
destruct origin as[s|];[|exact(Yi4c x z ev)].
intros(_&Roof&_)Eq Keep;change scratchEnd with 2965299200 in Roof.
unfold parent_watch,Yl in*;rewrite Keep;[exact Eq|].
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi4h {F} origin(o x z:state 64 F)ev rec:Yx z=Yx x ->Yi4f origin o ev rec x ->Yi4f origin o ev rec z.
Proof.
intros E(B&Watch);split;[exact(Yqe o x z ev rec E B)|].
destruct origin.
- unfold parent_watch,Yl in*;rewrite(f_equal fst E:memory z=memory x);exact Watch.
- exact(proj2(Yi4U o x z ev rec E(conj B Watch))).
Qed.
End QcLW.
Module QcLX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QBC Qcj Qk9 Qql QT Qky QcLK QcLO QDt QcLR QAO QcLL QcLP Qxy QcLT QkX Qaw QaF Qao Qbo Qah Qg0 Qkg Qte QsF QQ QbM QfO Qax QcDS Qac QSp Qai Qgv Qaq QJ QgT Qab QfM QY QN Qkl SiteTracker QG Qae Qak Qn2.
Import QcLW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Theorem Yi4i saved input ctxt s0 k(d s t o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d nonce_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Yi4N s ->qbb o ev rec s ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros D start Site Rd U P Run Low Fr Gap Seed I Fits.
apply(Yi4g saved s t ev Fr Fits);intros cell Above.
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Visit.
destruct Seed as[Seed|Indexed].
2:{ destruct Indexed as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&Tables&Addr&Key&J&Floor).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yfq s ev rec(proj1(proj1 I)))as(sp&Sp&Bound&Cap).
destruct(Yi45 input ctxt s0 k d s t key lower bs pl rows n bo arr tx log builder msg fence first ret sp D Site Rd U P Ms Tables Addr Key J Sp Floor Run Low)as(_&High).
exact(High cell ltac:(lia)ltac:(lia)). }
destruct Seed as((bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Phase&Addr) &Sites).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yac _ _ _ D)as Base.
pose proof(Yi4B start s Map Base Visit)as Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yfq s ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
set(H:=fun x:S=>forall a,w2n rec<=w2n a ->memory x a=memory s a).
enough(Final:H t)by exact(Final cell ltac:(lia)).
refine(Yhi9 s t ret(fun x=>H x/\YgH x)H Ms(conj(fun a _=>eq_refl)Init)_ _ _ _ _ _ Run).
- intros u v E A;change(H(Yj v) /\YgH(Yj v));rewrite E;exact A.
- intros u v E A;change(H(Yj v));rewrite E;exact A.
- intros en last v At Frame Arg(Old&Heap)Get.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Get)as Time.
split.
+intros a Hi;rewrite<-(Old a Hi).
exact(YKd input ctxt s0 k en last v a sp lower bs pl rows n bo arr tx log builder msg fence first D Root(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Frame RM)key(readable_frame true s en tx key Frame Phase)(Arg key Addr)ltac:(rewrite(f_equal globals Frame:globals en=globals s);exact Sp)ltac:(lia)ltac:(lia)U P Get ltac:(lia)).
+exact(Yw8 QG.entry_call start 0(proj1 Map)Base(Ywo start Map Base)(Yh guestFn_get_account,en)Root eq_refl _ _ Get Logic.I(N.le_0_l _)Heap).
- intros pre At(_&hp&Ptr&_&Hi&Al);exists hp;exact(conj Ptr(conj Al Hi)).
- intros pre updated hp next At(Old&h&Ptr&Lo&_) [Before After Al Span _ _ _ _ _]Keys Keep.
split.
+intros a Hi;rewrite(Keep a ltac:(lia));exact(Old a Hi).
+unfold Yn in Before;rewrite Ptr in Before;injection Before as<-.
exists next;split;[exact After|split;[exact(N.le_trans _ _ _ Lo(proj1 Span))|exact(conj(proj2 Span)Al)]].
- intros en last v At Arg(Old&_)Edit a Hi.
destruct(Sites en At)as(b&p&r&count&out&ar&tr&l&bu&m&f&fst&Layout).
rewrite<-(Old a Hi).
exact(Yi49 input ctxt s0 k en last b p r count out ar tr l bu m f fst v a D Map(reached_trans _ _ _ _ _ _ Visit At)Layout ltac:(lia)Edit).
Qed.
Local Abbreviation prefix:=(before_mark Yto Yc4).
Lemma Yi4j saved input ctxt s0 k lower(a u h o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yc4 h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->YVk prefix h(strlit "increment_nonce")Yi4N ->YhW prefix h(Yi4f saved o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4Y input ctxt s0 k lower a u h o ev rec site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u h x z Yto Yc4 site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4i saved input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yqe o x _ ev rec eq_refl Ix)Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Lemma Yi4k saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhW(before_mark mark body)h(Yi4f saved o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4T input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxf _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMX start a Yz lower site' x args Map(Qaw.Yac _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKJ(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Order&_).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YSt(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m& -> &Lo&Hi&Gm).
destruct(YX6(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
apply(Yi4g saved x z ev Fe Fits);intros addr A;apply Outside;unfold Yye;lia.
Qed.
End QcLX.
Module QD4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QgL QwQ QJn Qb3 QbfY Qez QlV QZ QU QcLI QcLP QcLQ Qan QaF Qao QbO2 Qkg Qte QQ QbM Qac Qai QJ Qab Qaj QY QN Qkl Qdf QG Qad QcLX QcLW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi4l(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\Ya s(strlit "kind")(n2w 2) /\ Yl s m 32=panSem.Word ca/\Ycj s bs tx msg fence first ca.
Lemma YoH(x y:S)bs pl rows n bo arr tx log builder msg fence first ca:let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycj u bs tx msg fence first ca in Yj y=Yj x ->Tables x ->Key x ->Tables y/\Key y.
Proof.
intros Tables Key Eq Tbl K;split.
- exact(Yef x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yci x y bs tx msg fence first ca(Ya4 x y _ _ _ _ _ Eq)K).
Qed.
Theorem Yi4m input ctxt s0 k lower(d u s z o:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d YgM s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->mapped s ->Yi4l s ->qbb o ev rec s ->evaluate(YgM,s)=(None,z) ->qbb o ev rec z/\Yl z ev 112=Yl s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&T&J&Floor&Cm&Kind&Cell&K)I Pre.
destruct(Yi4S s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(YoH s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3x input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&_&High&_).
destruct(YoH b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YUF c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&_).
pose proof(Yci c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YoH v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya8 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:Yi4N e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd)Floor)))). }
destruct(Yfq s ev rec(proj1(proj1 I)))as(sp&_&Bound&Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n Yy)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia]. }
assert(Ie:qbb o ev rec e).
{ refine(YDs o s e ev rec Fe Gap _ Preserve(proj1 I)(proj2 I)).
+intros key In.
rewrite(f_equal globals E:globals e=globals v), (YggK c v guestFn_mark_account_created rv(proj1 Mc) (or_intror(or_introl eq_refl))Mark key In), (f_equal globals B:globals c=globals b), (YggK a b guestFn_destroy_storage ret(proj1 Ma) (or_introl eq_refl)Del key In), (f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(YhJ o f z ev rec F(Yi4O input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie)).
- rewrite(f_equal(fun state=>Yl state ev 112)F:Yl z ev 112=Yl f ev 112).
refine(Yi4i(Some s)input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia)Fe Gap Seed Ie _).
refine(Yi4g(Some s)s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End QD4.
Module QcLY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qyp QlV QT Qlh QJ Qab QN QHY QbDx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QCA QfO QL4 Qaj.
Lemma Yi4n(s t:S)err:code s=Yi ->evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->exists z,reached(Yh guestFn_start_child)s YgM(YiP s) /\ evaluate(YgM,YiP s)=(None,z) /\Yx t=Yx z.
Proof.
intros C Run;rewrite start_child_exn_shape in Run|-*.
destruct(Yd6Y true _ _ _ _ _ _ err Run)as(v&u& [= <-] &B& ->).
lazymatch type of B with evaluate(?q,_) =_=>change(evaluate(q,YiP s)=(Some(Exception evm_tag err),u))in B end.
destruct(YGX YgM _(YiP s)u err C ltac:(vm_compute;reflexivity)B)as(z&Pre&Tail).
exists z;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
split;[exact Pre|].
destruct(YLj _ _ _ _ _ Tail)as[(r&_&Guard)|(v&Guard&Rest)].
- destruct(YdIR _ _ _ _ _ _ Guard)as(M&G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
rewrite(evaluate_code_invariant _ _ _ _ Pre)in Cv;change(code v=code s)in Cv;rewrite C in Cv.
destruct(YGX panLang.Skip _ v u err Cv eq_refl Rest)as(w&Skip&Start).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YGX YdIQ _ v u err Cv ltac:(vm_compute;reflexivity)Start)as(y&Open&After).
exact(YdAO y u err(eq_trans(evaluate_code_invariant _ _ _ _ Open)Cv)After).
Qed.
End QcLY.
Module QcLZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgL QbfP QlV QZ QT QU QD4 QcLY Qxy Qan QaF Qao Qah Qkg Qte QQ QfO QCA Qac Qai QJ Qab Qaj QY QN Qdf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yi4o(s:S):=exists bs pl rows n bo arr tx log builder msg fence first m ca,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yl s m 32=panSem.Word ca/\Ycj s bs tx msg fence first ca.
Definition Yi4p(s:S)msg:=exists bs pl rows n bo arr tx log builder fence first m ca,Ybu s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n YG<=w2n bs/\ Ya s(strlit "cm")m/\ Yl s m 32=panSem.Word ca/\Ycj s bs tx msg fence first ca.
Lemma Yi4q msg(s t:S)err:code s=Yi ->Yi4p s msg ->evaluate(Yit,s)=(Some(Exception evm_tag err),t) ->exists en z,(Yi4p en msg/\Ya en(strlit "kind")(n2w 2) /\ FLOOKUP(locals en)(strlit "cm")=FLOOKUP(locals s)(strlit "cm")) /\reached Yit s YgM en/\Yj en=Yj s/\ evaluate(YgM,en)=(None,z) /\Yx t=Yx z.
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&T&J&Floor&Cm&Cell&K)Run;unfold Yit in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]last]eqn:Body;[destruct r|];try discriminate Run.
1:destruct(negb _)in Run;discriminate Run.
injection Run as -> -> <-.
assert(At:reached Yit s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)];exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]. }
change(extra.OPT_MMAP(eval s)QbfP.create_args=Some vs)in A.
cbn[QbfP.create_args extra.OPT_MMAP eval]in A;rewrite Cm in A.
destruct(FLOOKUP(locals s)(strlit "child_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "child_mem_mark"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
destruct(Yi4n(set_locals ls(dec_clock s))last err C Body)as(z&R&Pre&Data).
exists(YiP(set_locals ls(dec_clock s))),z.
split.
{ subst ls;split;[|split;[reflexivity|rewrite Cm;reflexivity]];exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca.
lazymatch goal with|-Ybu ?en _ _ _ _ _ _ _ _ _ _ _ _/\ _=>destruct(YoH s en bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks)end.
exact(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell Ks))))). }
exact(conj(reached_trans _ _ _ _ _ _ At R)(conj eq_refl(conj Pre Data))).
Qed.
Lemma Yi4r(s t:S)err:code s=Yi ->Yi4o s ->evaluate(Yit,s)=(Some(Exception evm_tag err),t) ->exists en z,Yi4l en/\reached Yit s YgM en/\Yj en=Yj s/\ evaluate(YgM,en)=(None,z) /\Yx t=Yx z.
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&Seed)Run.
assert(At:Yi4p s msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder;exact Seed).
destruct(Yi4q msg s t err C At Run)as(en&z& ((b&p&rs&ct&out&ar&tr&l&build&fence&first&m&ca&T&J&Floor&Cm&Cell&K) &Kind&_) &Rest).
exists en,z;split;[|exact Rest].
exists b,p,rs,ct,out,ar,tr,l,build,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))).
Qed.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Lemma Yi4s input ctxt s0 k lower(a u w last o:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yit w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->Yi4o w ->qbb o ev rec w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last/\Yl last ev 112=Yl w ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(Yi4r w last ex(proj1 Mw)Seed Run)as(s&z&Ready&At&Frame&Pre&Data).
destruct(Yi4m input ctxt s0 k lower a u s z o ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd At)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw At)Ready(YhJ o w s ev rec Frame I)Pre)as(Q&Slot).
split;[exact(Yqe o z last ev rec Data Q)|].
unfold Yl in Slot|-*;rewrite(f_equal fst Data:memory last=memory z),Slot,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
Lemma Yi4t input ctxt s0 k lower(a u w last o:S)ev rec ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yit w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->Yi4o w ->qbb o ev rec w ->evaluate(Yit,w)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap Seed I Run.
exact(proj1(Yi4s input ctxt s0 k lower a u w last o ev rec ex D U P Root Rd DRun Cut Fe Gap Seed I Run)).
Qed.
End QcLZ.
Module QcLa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXy QcCj QcCW Qc3d QdW Qb8 Q9x QcE QT QU Qcc Qaw QHG Qah QbQ8 QK4 Qb7 QQ Qac QJ QY QN QG QcHy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panLang.
  Theorem Yi4u input ctxt s0 k b t bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YaO b ->evaluate(YjV,b)=(None,t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbT b bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros D start Checked Rb Run Ws Pl Low Cat.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(Yf6 start M(Yac _ _ _ D)(Yf7 _(proj1 M)Checked))as[U P].
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(Y14 b t Yk7(proj1 Mb)Run)as(ls&rv&z&Body& -> &Rs&Entry).
set(sys:=set_locals ls(dec_clock b))in*.
assert(Site:reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Rs].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Rb Site)as Root.
destruct(Yg2C input ctxt s0 k b sys D Rb Site U P)as(_&_&_&_&_&_&ws&Wh&_&Sw&_).
rewrite Ws in Wh;injection Wh as<-.
destruct(YXZ start b 0 M(Yac _ _ _ D)U P Rb(N.le_0_l _))as(before&Rbefore&ToB&BeB&_).
destruct(YYg input ctxt s0 k 0 D U P before Rbefore(N.le_0_l _))as(be&hp&Be&_).
rewrite Be in BeB.
pose proof(YhRj input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB)as Room.
pose proof(YgPC Yk7 sys input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root)as Band.
destruct(YhgY input ctxt s0 k b sys z 0 bs pl rows n bo arr cell(be+n2w 32)%w rv D Rb Pl Entry Root U P(N.le_0_l _)Body Cat Sw Low Band Room(fun j=>YhgE Yk7 sys j input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb(N.le_0_l _)Cat BeB Entry Root))as(Early&Join&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(Yyf b sys bo arr pl rows n bs cell Mb eq_refl Cat)as C.
destruct(YhUw input ctxt s0 k b sys z rv 0 bs pl rows n bo arr cell D Rb Pl Root Body(N.le_0_l _)U P Low Early Join C)as(Final&_).
exact(Yyf z(set_locals(locals b)z)bo arr pl rows n bs cell(YI _ _ _ _ Body Ms)eq_refl Final).
Qed.
End QcLa.
Module QcLb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbc QDG QgL Qb3 Qbhx Q0n QT QU Qan Qah Qgo Qsr QQ QbM Qbd Qac Qai QJ Qab QY QN QG Qay QcLM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import alignment.
Theorem Yi4v input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs<=w2n(YD bs) ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Ycj en bs tx msg fence first key ->Ya en(strlit "addr")key ->Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Ycb en z bs tx msg fence first/\ (forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Out.
assert(Ez:Yj z=Yj last)by(rewrite<-Out;reflexivity).
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
pose proof(reached_trans _ _ _ _ _ _ At0 At)as Site.
pose proof(YfE en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yci en x bs tx msg fence first key(Ya4 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlY x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx&Bl).
assert(Arg:Ya x(strlit "addr")key)by reflexivity.
pose proof(Ygnb input ctxt s0 k x y _ key lower bs pl rows n bo arr tx log builder msg fence first D Site U P ltac:(lia)Floor Order Index Tx Bl Arg B)as Post.
pose proof(YgYn input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D Site U P B ltac:(lia)Floor key Tx Bl Arg(proj1 Index))as Pass.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split;[apply(YfE last z _ _ _ _ _ _ _ _ _ _ _ _ Ez);exact(Yi1 y last _ _ _ _ _ _ _ _ _ _ _ _ Post Data Dom Byte)|].
split.
- intros X R.
pose proof(Pass X(Ya4 en x _ _ _ _ _ eq_refl X R))as Ry.
exact(Ya4 last z _ _ _ _ _ Ez X(YTa y last bs tx msg fence first X Ry Data Dom Byte)).
- intros sp Sp.
rewrite(f_equal globals Ez:globals z=globals last),(f_equal snd Data:globals last=globals y).
exact(Yi4C x y sp _ Me Sp B).
Qed.
End QcLb.
Module QcLc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT9 QT Qag QaW Qa7 QlU Qbg QcY Qd2 Qaf QJ Qks QN QG QnX Qjb.
Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=if Yea p then[]else match p with|Seq a b|If _ a b=>preceding_calls a++preceding_calls b|While _ b|Dec _ _ _ b=>preceding_calls b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b|Call _ f _=>[f] |_=>[]end.
Local Fixpoint preceding_functions fuel seen pending:=match fuel,pending with|S k,f::tail=>if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail else preceding_functions k(f::seen)(preceding_calls(YcMI f)++tail) |_,_=>seen end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.
Local Example witness_after_initialization:forallb(cut_entry Yea witness_read_suffix before_name)(functions guestAst)=true/\ Yfu Yea witness_read_suffix before_name QG.entry_call=true/\ Yfu Yea witness_read_suffix before_name(Yh guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example nibble_stable:keeps_key YaG Ytq YeH=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Theorem Yi4w input ctxt initial k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_ws_storage_root_of)s ->YcuB s YaG 64.
Proof.
intros D start Visit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&st&K&Before&After).
pose proof(Yc3 Yea _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcvU input ctxt initial k st D Before)as(bs&ptr&B&P&Fit).
pose proof(YJ _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Code(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After));exact P.
Qed.
End QcLc.
Module QcLd.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbch Qbci QT Qa2 Qah QQ Qac Qai QhN QJ QN QG Qb3n Qae Qad.
Import Qbcj QcLc Qbcn QbcY Qb9g Qb9m QrE QaK QbO2 QEJ Qte Qkg Qkl QY Qab Qao QU QbM QgT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem Yi4x input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZx _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(YhJ o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycs s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf47 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YhJ o s x ev rec Ex I)as Ix.
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Sp&Floor&Cap).
assert(Iy:qbb o ev rec y).
{ refine(YDs o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold YxW,frame_keys in*;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(Yf3c x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
pose proof(YhJ o y a ev rec Ea Iy)as Ia.
apply(YhJ o b t ev rec Et).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4w input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxW ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold YxW;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya8 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
refine(YDs o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name YgZn \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold YgZn;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbN _ _(@YnJ _ name)root_read(All name InK)a b _(proj1 Ma)Read).
+rewrite Spa;exact(YgZm a b sp q Ma Spa Read).
- intros addr Hi;refine(YgZe input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
Qed.
End QcLd.
Module QcLe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbw Q2h QbcW Q7H QbcB Qas QT QU Qaw Qan Qao Qah QQ Qdc Qac Qai QRr QJ Qfn QY QN QtL QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QbcJ QaK QgT QnN QTy QeG Qlb QbM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yi4y input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yfr en tx 8 20 target ->Yfr en bs 72 20 target ->Ya en(strlit "addr")target ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Yam z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Root U P Time Sponge RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yh guestFn_get_account)en)as Visit.
destruct(Yd7y input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite YwS in Visit,Run,Root.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qdc.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ya8 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
pose proof(proj1(YgYl input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target(YoN en e _ _ _ _ eq_refl Tk) (YoN en e _ _ _ _ eq_refl Bk)K(Ycs en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)))as Ry.
destruct Ry as(hp&old&fresh&warm&L).
pose proof L as(Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgZG start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret M0(Qaw.Yac _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(YrW y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out) (G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(YJm y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (Yt4 y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End QcLe.
Module QcLf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT QU Qao Qbo Qte QQ QbM Qac Qai Qaf Qaq QJ QgT Qab QnN QY QaK QN Qkl QG QaT Qak.
Import QSp QsF Qkg QaF SiteTracker QfM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcLO QcLd QcLe QbcY QfO Qfn QbM QgT QY QnN Qan QaK QU Qte.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Definition deploy_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,w2n YG<=w2n bs/\ Yam en bs pl rows n bo arr tx log builder msg fence first/\ Yfr en tx 8 20 target/\Yfr en bs 72 20 target/\ Ya en(strlit "addr")target.
Theorem Yi4z input ctxt s0 k(en z o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr)I.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya8 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycs en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YoN en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi4y input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target D Root U P ltac:(lia)Sponge Re Te(YoN en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(Yfq en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi40 input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YhJ o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
apply(YhJ o last z ev rec Frame).
pose proof(Ya8 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(Yi4x input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key(Ycs mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YhJ o mid x ev rec eq_refl Im)).
Qed.
Lemma Yi50 input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->YVk(before_mark mark body)h(strlit "account_deployable")deploy_seed ->YhW(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4z input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yqe o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QcLf.
Module QcLg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLM Qbc QT QU Qod QaF Qao QEJ Qbo Qah QbO2 Qkg Qte QsF QQ QbM Qbd Qac Qai Qaq QJ QY Q3H QaK QN Qkl QG Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QSp QfM SiteTracker QcLO QcLf Qan QbaF QaQ Qgo.
Import alignment.
Theorem Yi51 input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,YHx true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YTo en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4C x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3z input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y77 en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y77 en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y77 en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y77 en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(Yqe o last _ ev rec eq_refl(YDs o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma Yi52 input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->YVk(before_mark mark body)h(strlit "is_account_alive")Y8L ->YhW(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Ys8 a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqe o x _ ev rec eq_refl Ix).
destruct(Yfq _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi51 input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Definition Yi53(s:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first addr owns,w2n YG<=w2n bs/\Yd7 s bs pl rows n bo arr tx log builder msg fence first/\ Y7 s bs tx msg fence first owns/\owns addr 24/\aligned 3 addr/\Ya s(strlit "addr")addr.
Lemma Yi54 s:Yi53 s ->deploy_seed s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&owns&Floor& (RM&Cache&Read) &Own&Room&Al&Addr).
destruct(YWy s bs tx msg fence first addr(ex_intro _ owns(conj Own Room))Al Read)as(Tk&Bk).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj Floor(conj RM(conj Tk(conj Bk Addr)))).
Qed.
Lemma Yi55 s:deploy_seed s ->Y8L s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&addr&_&RM&Tk&_&Addr).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj RM(conj(or_intror Tk)Addr)).
Qed.
End QcLg.
Module QcLh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QaC QgL Qb9E Qb8f QbNn Qbl QYG Qado Qdi QZ QT QU Qv8 QtM QQ Q7z Qcy Qadp QJw QXD QsM QN0 Qb8c Qbi QaK QaQ QN Qat Qau QrE QaT Qae QbC Qa0 QcN.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
  Lemma Yi56 {F}(x:state 64 F)bs tx msg fence first ca hp row:let spec:=Build_record_table 152 20 24 4 in Ycj x bs tx msg fence first ca ->Yl x msg 152=panSem.Word(Yq row) ->Yn x hp ->Ybi x hp row ->YKg hp row ca.
Proof.
intros spec(Al&_&owns& (top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&T&Group&_&Bounds) &Own)Slot H Ready.
pose proof(Ydf x hp top H Ptr)as Eq;subst top.
destruct(Ybq x msg message_access_rows warm spec T(or_introl eq_refl))as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R&Apart).
assert(Eq:row=actual)by(apply(Ya9 x hp hp row actual Ready R);pose proof(proj2 Field)as B;change(Yl x msg 152=panSem.Word(Yq actual))in B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_&_&End).
change(Yau row=20)in Bytes.
refine(YecI hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
Theorem Yi57 {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->warm_binding s msg r ->YaR s hp r ->Yn s hp ->YKg hp r key ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ Yf2U s t tx hp/\exists top,Yn t top/\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Row H Q ArgD Key Val Run.
pose proof(Ydf s hp h0 H Ptr)as E;subst h0.
destruct(Yfwd s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybq s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya9 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Yla s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:Yf2U s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YYw off I)as(specQ&InSpec&Mut&E);subst off.
destruct(Ybq s tx tx_rows fresh specQ Tx InSpec)as(preR&row&postR&Parts& (Sq&_)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Ya9 s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yq r<>Yq q)by(intro Bad;exact(Yf0a(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(YfK _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(YpX s t hp ret M H A Max Run)as(_&top&P&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Next:exists arrays,Ydd t top owns(front++YdP r arrays::post) /\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a).
{ destruct(YeIc s t hp r key value ret Row H A Max Q M ArgD Key Val Run)as[Same|(ns&ord&stop&Ps&_&Grown)].
- exists(table_arrays_at r);replace(YdP r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(YrQ _ _ _ _ Same(proj1 Span))as New.
exact(YdEP s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Ydf t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdER s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays&Group&W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YDj s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdP r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YWq t msg _ pre r post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YC;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++YdP r arrays::post))with(front++YdP r arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QcLh.
Module Q8q.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QSt QaC QaD QUx QgL Qb3 QeP QZ QT QU QcLh QkJ Qao Qgo QaL Qsr QQ Qg7 QYK Qbm Qab Qbk QN Qau Qay QaT Qc2 QiF Qae QcN Q5x QSK Qlz QdA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yi58 {F}(s t:state 64 F)child tab key:mapped s ->Ya s(strlit "contract_address")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->evaluate(YuG,s)=(None,t) ->exists YM7 fin rv,Yj YM7=Yj s/\Yj t=Yj fin/\locals t=locals s/\ Ya YM7(strlit "t")tab/\Ya YM7(strlit "key")key/\ Ya YM7(strlit "value")(n2w 1) /\ evaluate(Yh guestFn_htab_set,YM7)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev(D&Slot)Run.
destruct(Ydi s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaE warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yj z=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(panSem.code entry)with(panSem.code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(YM7:=st)in*end.
exists YM7,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.
Theorem Y9P {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Yl s msg 152 ->Ykx s msg 152 ->Ya s(strlit "contract_address")ca ->Ycj s bs tx msg fence first ca ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YuG,s)=(None,t) ->locals t=locals s/\Ycj t bs tx msg fence first ca/\ Yd7 t bs pl rows n bo arr tx log builder msg fence first/\ Yfm s t bs tx msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi58 s t ev(Yq r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en msg 152=Word(Yq r))by(rewrite(f_equal(fun x=>Yl x msg 152)Entry:Yl en msg 152=Yl s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(Yij s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi56 en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Pass:Yfm s t bs tx msg fence first).
{ intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(YiT en bs tx msg fence first O X Rm(Ya4 s en _ _ _ _ _ Entry X Old))as Joined.
exists Both;split;[|intros;now right].
refine(YhO fin t bs tx msg fence first Both Exit _).
refine(proj1(Yi57 en fin bs tx msg fence first r hp ca(n2w 1)rv Both _ _ _ Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
split;[exact Names|split;[exact(YTX s t bs tx msg fence first ca Pass Created)|]].
split;[|exact Pass].
destruct(Pass O(proj1 I))as(Y&Rt&Inc).
refine(YfE fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit(conj _(conj _ _))).
+exact(Yex fin bs tx msg fence first O Y(YhO t fin bs tx msg fence first Y(eq_sym Exit)Rt)Inc).
+exact(YdZz en fin bs pl rows n bo arr tx log builder msg fence first(YD bs)warm_fields(Build_record_table 152 20 24 4) (Yq r)ca(n2w 1)rv Rm Cache(or_introl eq_refl)eq_refl SlotE Me Tab Key V SetCall).
+exact(Ydcz en fin bs pl rows n bo arr tx log builder msg fence first(Yq r)ca(n2w 1)rv Rm Idx SlotE Me Tab Key V SetCall).
Qed.
End Q8q.
Module Q5Y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QVU QaC Qbw QaD QZ QT QU Qky Qcl Qao Qbo QbO2 Qkg Qte QsF QQ Qbm Qkm Qaq Qab Qbu QfM Qbk QDq QjN QaK QN Qkl Qau SiteTracker QaT Qc2 QiF Qae QbC Q5x Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Theorem Yi59 {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->Ybi s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(Y8(memory s)ev 168))by apply Ybt.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s ev 168(Y8(memory s)ev 168)Ev D(Ybt s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YM2 en fin hp r addr(n2w 1)rv(YyR s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YYo en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YDs o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
exact(YhJ o fin t ev rec FrT(conj Bf Pf)).
Qed.
Definition Yi5A(s:S)ev:=exists hp r,Yl s ev 168=Word(Yq r) /\ Ybi s hp r/\ Yn s hp/\ w2n hp<=w2n Yy.
Lemma Yi5B(s:S)ev bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 168=Yl s msg 152 ->Yi5A s ev.
Proof.
intros(hp&old&fresh&warm&Hp&_&Lim&_&_&_&_&_&_&_&_&_&Warm&Group&_)Link.
destruct(Ybq s msg message_access_rows warm(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&r&post& -> & (_&Cell) &_).
exists hp,r;split;[rewrite Link;exact Cell|].
split;[|exact(conj Hp Lim)].
refine(proj1(proj1 Group r _));apply in_or_app;right;apply in_or_app;right;now left.
Qed.
Definition YXT:=match before_mark gc_m2 Yhs with Seq _ b=>b|_=>panLang.Skip end.
Lemma Yi5C(s o:S)ev rec site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi5A s ev ->YN site(strlit "warm_address")args ->YhW(before_mark gc_m2 Yhs)s(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp&row&Cell&Ready&Hp&Lim)Here x p ls rt r z Route Ix Enter Body Fl.
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address") [Var Local(strlit "contract_address")])YXT)s site x)in Route.
assert(E:x=s).
{ destruct(YeE _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeOB _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1(proj1 Ix))as Ex.
destruct(Yfq s ev rec Ex)as(sp&_&Low&High).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yi59 en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell(YyR s en hp row eq_refl Ready)Hp Lim Addr(Yqe o s en ev rec eq_refl Ix)Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4W en z ex(proj1 M)Body).
Qed.
End Q5Y.
Module Q9p.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbw QUx QgL Qb3 QZ QT QU Qky QcLg QcLO Q8q Q5Y QkJ Qan Qcl Qao Qbo QaG Qgo Qsr QsF QQ Qac QSp Qbm Qkm QJ Qab Qbu QjN QN SiteTracker Qay.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qa9 QdA.
Definition Yi5D(s:S)ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yl s ev 168=Yl s msg 152/\Ykx s msg 152/\ Ya s(strlit "contract_address")ca/\Ycj s bs tx msg fence first ca/\ Yd7 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yal bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Yct bs tx msg fence first s sender.
Definition Yi5E(t:S):=exists bs pl rows n bo arr tx log builder msg fence first ca,w2n YG<=w2n bs/\Yd7 t bs pl rows n bo arr tx log builder msg fence first/\ Ycj t bs tx msg fence first ca/\Ya t(strlit "contract_address")ca/\ w2n bs<=w2n(YD bs) /\exists ev,YH ev/\YF t ev.
Lemma Yi5F(s t:S)ev:mapped s ->Yi5D s ev ->evaluate(YuG,s)=(None,t) ->Yi5E t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&_)Run.
destruct(Y9P s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj It(conj KeyT(conj _(conj _ _)))));[unfold Ya;rewrite Names;exact K|pose proof(proj1 Order);lia|].
exists ev;split;[exact Fr|].
destruct(Yi58 s t ev(Y8(memory s)ev 168)ca M K Ev(conj(Ycn s ev 168 M Fr ltac:(lia)eq_refl)(Ybt s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals t=globals fin), (YYo en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
Qed.
Lemma Yi5G(s:S)f p ls rt expected:mapped s ->Yi5E s ->FLOOKUP Yi f=Some([(strlit "addr",One)],(expected,One)) ->QJ.entry_call s f QUx.Yo3 p ls rt ->Yi53(set_locals ls(dec_clock s)).
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Floor&Ix&Created&K&_)Fn(vs&Args&Look&_).
rewrite(proj1 M)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr&_).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s)).
destruct(Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)as(Al&_&X&R&Own).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,X.
exact(conj Floor(conj(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (conj R(conj Own(conj Al Addr))))).
Qed.
Definition Yi5H:=match YXT with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yi5I(s:S)ev:mapped s ->Yi5D s ev ->YVk(before_mark gc_m2 Yhs)s(strlit "is_account_alive")Y8L.
Proof.
intros M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(u&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5H)u site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&_&_&_&_&Rest)].
+pose proof(proj2 Here)as Eq;subst args.
apply Yi55;apply Yi54.
exact(Yi5G u(strlit "is_account_alive")p ls rt(Yh guestFn_is_account_alive)Mx(Yi5F s u ev M Seed Warm)ltac:(vm_compute;reflexivity)Enter).
+exfalso;exact(YfU _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
Qed.
End Q9p.
Module QcLi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN Qao QaK Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QEJ.
Import SourceSemantics.
Import QJ Qab QbM QbYM.
Import Qp6 QbO0 Qb0 Qbu Qaa Qcl QZ QkQ QkJ Qau Qhv.
Lemma Yi5J {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Ygh s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Ykx s msg 152/\Ykx s msg 160.
Proof.
intros(_&_&_& (L&H) &a&b&RM& (floor&Rows) &_).
split;intros hp Ptr;destruct(YyQ s bs tx hp msg fence first _ ev floor a b RM Ptr Rows L H)as(A&B&_&_&Ra&Rb&_).
- exists a;split;[rewrite A,L;apply Ybt|exact Ra].
- exists b;split;[rewrite B,H;apply Ybt|exact Rb].
Qed.
Lemma Yi5K {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:YH ev ->w2n rec<=w2n ev ->Ygh s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YZ t -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) -> (forall off,off=152 \/off=160 ->Yl t msg off=Yl s msg off) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->YbV t msg 152 ->YbV t msg 160 ->Ygh t ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Gap(_& (fp&sp&Fp&Sp&Bound) &St& (L&H) &_)Arena Keys Hi Slots RM W1 W2.
assert(Links:Ybh t ev msg).
{ pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
unfold Ybh,Y8 in*;unfold Yl in Slots.
split;rewrite Hi by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);rewrite Slots by auto;assumption. }
split;[exact Arena|split].
- exists fp,sp;rewrite !Keys by(cbn;tauto);auto.
- exact(conj(Yfx5 s t ev rec(w2n rec)Fe Gap Keys Hi St) (conj Links(Yf6J t ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2))).
Qed.
End QcLi.
Module QcLj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qay QT QN QQ Qao Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QRL QajV.
Import SourceSemantics.
Import QcLA QG Qai Qa9 Qah Qac QJ Qab QbM QbYM.
Import Qp6 Qbu Qaa Qcl QZ Qau Qgo.
Import QcLi Qaja QbGy Q3H.
Local Abbreviation gc:=(Yh guestFn_get_code).
Theorem Yi5L input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start gc en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(gc,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec<=w2n ev ->Yal bs tx ->Ygh en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YD bs)) ->Ygh z ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap(Lo&Hi)Live(RM&Cache&Ix)Sk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Men.
pose proof Live as(Arena& (fp&sp&Fp&Sp&_&SpRec) &_&Links&a&b&_& (floor&Rows) &_).
pose proof Arena as(hp&f&top& (_&_&Top) &_&_&Bot&Bound&_).
rewrite Sp in Top;injection Top as<-.
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr).
{ intros q H;apply(Ydc2 en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run).
change(scratchStart<=w2n q);lia. }
assert(Slots:forall off,off=152 \/off=160 ->Yl z msg off=Yl en msg off).
{ pose proof RM as(h&old&fresh&warm&_&_&Limit&_&_&Fence&End&First&_).
intros off I;unfold Yl;apply(Yfcy en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run);rewrite Yo by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Limit;lia);lia. }
destruct(YdcK en z bs pl rows n bo arr tx log builder msg fence first ret floor ev a b Men RM Sk Lo Hi Fe Rows Links Run)as(next&A&B&_&_&Ra&Rb&_).
pose proof(proj1(YdaB en z bs pl rows n bo arr tx log builder msg fence first ret RM Cache Lo Hi Men Sk Run))as Rz.
refine(Yi5K en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live(Yg9m input ctxt s0 k lower en z gc _ D U P At Yi3X Yi3Y Run Logic.I Low Arena) (Yi3V en z _(proj1 Men)Run)High Slots Rz _ _).
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
- exists next,a;split;[|exact Ra].
rewrite Slots by auto;rewrite A,Ybt,<- (proj1 Links);unfold Y8;rewrite High by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
- pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
exists next,b;split;[|exact Rb].
rewrite Slots by auto;rewrite B,Ybt,<- (proj2 Links);unfold Y8;rewrite High by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End QcLj.
Module QcLk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qao Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import QRL QEJ.
Import SourceSemantics.
Import QG Qai Qan QU Qah Qac QJ Qab QjI QbM QbYM.
Import Qp6 Qau Qgo.
Import QcLi QbrR QQM Qbr5.
Local Abbreviation ga:=(Yh guestFn_get_account).
Theorem Yi5M input ctxt s0 k(en z:state 64 HostMemory.HostMemory)ev rec ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start ga en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(ga,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec<=w2n ev ->w2n YG<=w2n bs ->Ygh en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")key ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->Ygh z ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap Floor Live(RM&Cache&Ix)Ka HighKey Fit.
pose proof Live as(Arena& (fp&sp&Fp&Sp&_&SpRec) &_).
pose proof Arena as(hp&f&top& (_&_&Top) &_&_&Lo&Bound&_).
rewrite Sp in Top;injection Top as<-.
assert(SpLo:scratchStart<=w2n sp)by lia.
pose proof(Ygr en bs tx key Ix(or_introl(conj HighKey Fit)))as(Kp&_).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)by(intros a A;exact(Y5B input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yt1 en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMB en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
assert(Pin:Ypp en en bs tx msg).
{ split;[exact(conj Cache(conj Ix(Yi5J en ev rec bs pl rows n bo arr tx log builder msg fence first Live)))|auto]. }
destruct(Yh5A en input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first ret D At U P RM Ka(or_introl(or_intror(conj HighKey Fit)))Floor Run Low Pin)as(Rz& (Cz&Iz&A&B) &Slots).
split;[|exact(conj Rz(conj Cz Iz))].
refine(Yi5K en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live(Yg9m input ctxt s0 k lower en z ga _ D U P At Yg9k Yg9l Run Logic.I Low Arena)Gk High Slots Rz _ _).
all:destruct Rz as(h&old&fresh&warm&Ptr&_);exists h;auto.
Qed.
End QcLk.
Module QcLl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QN QQ Qao Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Import QG Qai Qan Qa9 QU Qgo Qah Qac QY QJ Qjc Qab QbM QbYM Qak QbI1 QhJ.
Import QcLj QcLk Qsr Qp6 Qaj.
Theorem Yi5N input ctxt s0 k ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec<=w2n ev ->Ygh ex ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ygh ef ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Fe Gap Ix Ready Order Addr High Fit Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
let T:=constr:(fun u:state 64 HostMemory.HostMemory=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first)in assert(Same:forall x y,Yj y=Yj x ->T x ->T y)by(intros x y E;exact(Yo0 x y ev rec ev bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))).
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi5M input ctxt s0 k en z ev rec v1 lower bs pl rows n bo arr tx log builder msg fence first target D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Fe Gap Sponge(Same ex en eq_refl Ix) (YfE ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)eq_refl High Fit)as(Iz&Rz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Same last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(YfE z en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as Ready2.
pose proof(proj1 Ready2)as RM2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPH input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ In2 Run0 Body2)as Tz2.
pose proof(Yi5L input ctxt s0 k en2 z2 ev rec v2 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In2)U P Body2 ltac:(lia)Fe Gap Order(Same z en2 eq_refl Iz)Ready2 Sk)as Iz2.
apply(Same last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
exact(Same u2 last2(Ykd _ _ _ _ Tail2)(Same z2 u2 eq_refl Iz2)).
Qed.
End QcLl.
Module QcLm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qjy Qab QcL9 QCI QbFd Qbd4.
Example price_setup_route op:(op=244 \/op=250) ->route_to price_site price_leaf Y4l(Yot op)=Some(YgaV op).
Proof. intros[->| ->];reflexivity. Qed.
End QcLm.
Module QcLn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qav QQ QbS5 Qaq QJ QN QCI QbS4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import Qac QU QIc ReachKey Q0h Qjy Qp6 QLg Qaj Qab Qao Qaf.
Import QbFd Qbc Qadl QIL.
Definition Yi5O f:=bool_decide(strlit "charge_gas"=f) ||bool_decide(strlit "extend_memory_cost2"=f) ||arithmetic_reader 12 f.
Definition Yi5P f:=Yi5O f||bool_decide(f=strlit "calculate_delegation_cost").
Example early_warm_check op:(op=244 \/op=250) ->rrk_check wcall wcx(wlf op)Yi5P(Yhu op)(Yot op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Example early_price_check op:(op=244 \/op=250) ->rrk_check QbFd.price_site QbFd.YfZd(wlf op)Yi5P(Yhu op)(Yot op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Theorem Yi5Q {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in forall site f args,Yi5O f=true ->YN site f args ->YdE7(Yot op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold Yi5O in Check;apply orb_true_iff in Check as[Effect|Pure].
+apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;eapply(YdEK op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs&A&Look&_);pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb3 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Yo0 x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
Theorem Yi5R {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in(forall site args,YN site(strlit "calculate_delegation_cost")args ->YdEz(Yot op)s P(Yhu op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->P s ->Ya s(Yhu op)(ev+n2w 240)%w ->forall mark allow,forallb(YaF mark allow)(functions guestAst)=true ->rrk_check mark allow(wlf op)Yi5P(Yhu op)(Yot op)=true ->forall site t,reached(Yot op)s site t ->mark site=true ->P t/\Ya t(Yhu op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Yo0 x y ev rec root bs pl rows n bo arr tx log builder msg fence first); [exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yi5Q op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,wlf op q=true ->forall x y,reached(Yot op)s q x ->P x ->Ya x(Yhu op)(ev+n2w 240)%w ->evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold wlf in L;apply orb_true_iff in L as[L|L].
- exact(YdF2 op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Geo L x y Rq Px E).
- apply Yg9s in L;subst q.
exact(YdFP x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,Yi5P f=true ->YN site' f args ->YdEz(Yot op)s P(Yhu op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold Yi5P in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(Yg9p mark allow(wlf op)Yi5P(Yhu op)(Yot op)s P(ev+n2w 240)%w Tr Leaves Calls Closed(Yot op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt&Kt).
exact(conj Pt Kt).
Qed.
End QcLn.
Module QJo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu QIc Qas QT QU Q0w QDd Qao Qgo Qbp QEa QQ Q3X Q8h Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac Qjy Qab Qaj QcL9 Qak Qp6 QCI Qbd4.
Import Qad Qai Qan Qa9 QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK Qaa QaJ.
Import Q0h.
  Definition Yse {F} main(start:state 64 F)(P:state 64 F->Prop):=forall site x args ls rt,reached main start site x ->YN site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args Yjt ls rt ->let en:=set_locals ls(dec_clock x)in P en ->forall pc l sh v y,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),y) ->P y.
Lemma Yi5S {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in Yse(Yot op)s P ->forall site args,YN site(strlit "calculate_delegation_cost")args ->YdEz(Yot op)s P(Yhu op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in*.
assert(Pen:P en)by(exact(Yo0 x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs&_&L&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YdFC en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.
Lemma Yi5T op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in Yse main start P ->reached main start(price_and_warm name(YdFQ op))s ->P s ->reached(price_and_warm name(YdFQ op))s delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*.
- destruct(Ygaa _ _ _ _(proj1(Ygab op Op)) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(Yjt,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Yo0 x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>pose proof(YdFJ en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi3U op mid x rv ev Op(YI _ _ _ _ Call Ms)(YXg z mid ev rv eq_refl Placed)_ Tail)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi5U input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=244 \/op=250) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhu op)(ev+n2w 240)%w ->Yse(Yot op)z P ->reached(Yot op)z(YgaV op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Yhu op)]Yjt ls rt ->reached QG.entry_call start Yjt(set_locals ls(dec_clock s))) ->reached(YgaV op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->YJU(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold YgaV,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yi1 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygaa _ _ _ _(proj1(Ygab op Op)) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi3n en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(Yjt,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Yo0 x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yay _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFJ en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFC en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3l input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi3p op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0 Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (Yi1 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YXg y mid ev rv eq_refl Placed)(Ydcr y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QJo.
Module QUF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU QDd Qav Qao QzK Qgo QQ Qaq QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac QY Qab Qaj QcL9 Qak Qp6 QCI QbFd Qbd4.
Import Qad Qai QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK Qaa.
Import QcLC QbS6 QzK QkX.
Import QcLD QaF QIU QbW Qar Qb0 Qhv QbM.
Import QcLm Qpx QJo QbS5 QsF ReachKey Q0h.
Import Qbd7 QuQ QyV Qfo.
Example paid_shapes op:(op=241 \/op=242) ->forallb(YaF(Yi3q op)outside_price)(functions guestAst)=true/\ excludes_site(Yi3q op)outside_price(YeI op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Lemma YTc input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhu op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3q]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(Ygao op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YPs x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya8 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi5N input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (Yo0 en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen) (Yi1 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End QUF.
Module QcLo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU Q0w QDd Qbe Qav Qao QzK Qgo Qbp QEa QQ Q3X Q8h Q8R Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac Qab Qaj QcL9 Qak Qp6 QCI QbFd Qbd4.
Import Qad Qai Qan Qa9 QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK Qaa QaJ.
Import QcLC QbS6 QzK QkX.
Import QcLD QbM.
Import QcLm Qpx QJo QbS5 QsF ReachKey Q0h.
Import Qbd7 QuQ QyV Qfo QUF Qbd6.
Definition Yi5V bs pl rows n bo arr tx log builder msg fence first(en:S):=Yd7 en bs pl rows n bo arr tx log builder msg fence first/\ exists key,Ya en(strlit "addr")key/\Yem en bs tx key.
Lemma Yi5W(x:S)bs pl rows n bo arr tx log builder msg fence first name key p ls rt:mapped x ->w2n YG<=w2n bs ->Yal bs tx ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Ya x name key ->Yem x bs tx key ->QJ.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->Yi5V bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros M Floor Order Ix Word Key(vs&Args&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
match goal with|-Yi5V _ _ _ _ _ _ _ _ _ _ _ _ ?en=>split;[exact(Yi1 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)|];exists key;exact(conj eq_refl(YB3 x en _ _ _ Key eq_refl eq_refl eq_refl))end.
Qed.
Lemma Yi5X op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Ygh mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd7 mid bs pl rows n bo arr tx log builder msg fence first ->YdFI mid ev val ->Ydcq mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->Yi5V bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaT. }
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YVi,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygaa _ _ _ _(proj1(proj2(Ygai op Op)))Mu R Mark)as(-> & ->).
destruct(Ydd2 g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Yo0 mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (Yi1 mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (Ydcr mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YXg mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(Ygai op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
refine(Yi5W u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi5Y input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhu op)(ev+n2w 240)%w ->Yse(YeI op)z P ->reached(YeI op)z(Ygah op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Yhu op)]Yjt ls rt ->reached QG.entry_call start Yjt(set_locals ls(dec_clock s))) ->reached(Ygah op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->Yi5V bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold Ygah,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yi1 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygaa _ _ _ _(proj1(Ygab 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi5W en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(Yjt,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Yo0 x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yay _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFJ en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFC en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3l input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi5X op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0 Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (Yi1 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YXg y mid ev rv eq_refl Placed)(Ydcr y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yi5Z input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeI op)e site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->Yi5V bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgaT price_site price_leaf Y4l price_leaf_closed _ _(proj1(Ygai op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(Ygao op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi5Y input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgX Yb5 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Yhu op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YPs s a _ _ _ l ty Call Enter)).
Qed.
End QcLo.
Module QXn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qao Qgo QQ QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qab QcL9 Qak QCI Qbd4.
Import Qsr QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK Qaa.
Import QcLC QbS6.
Import QcLD Qb9 QbM.
Import QcLm Qpx QJo QbS5 ReachKey Q0h.
Import QUF.
Import QcLo.
Import Qae Qds Qbi Qakf QaI QaN QVd Q3F Qadk QbA Qcs QIL.
Definition Yi5a {F}(x:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\ Yd7 x bs pl rows n bo arr tx log builder msg fence first.
Section Sender.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>Yi5a x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yi5b(x y:state 64 F):Yj y=Yj x ->P x ->P y.
Proof.
intros E(V&I);split;[rewrite(f_equal(@globals _ _)E:globals y=globals x);exact V|exact(YfE x y _ _ _ _ _ _ _ _ _ _ _ _ E I)].
Qed.
Lemma YFL(s t:state 64 F):P s -> (forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros(V&Rt&Cache&Idx)Keys Ev D B Keep.
split;[now rewrite Ev|].
pose proof Rt as(hp&_&_&_&H&Al&Lim&_&_&_&Top&End&_).
assert(Hp:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[apply(YXt s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H Hp Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(YdeO s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]].
Qed.
Hypothesis Fe:YH ev.
Lemma Yi5c a i:w2n a+8<=scratchStart ->i<=280 ->a<>(ev+n2w i)%w.
Proof.
intros L H ->;pose proof Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo in L by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi5d x y a e:Ywn[72;184]a e=true ->P x ->evaluate(panLang.Store a e,x)=(None,y) ->P y.
Proof.
intros Sq I Run;pose proof(proj1 I)as Ev.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YFL x y I);try assumption;try solve[rewrite(proj2(Ybm _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run))).
apply(Yi5c addr i Low);cbn in In;intuition lia.
Qed.
Lemma Yi5e x y f args p ls rt rv: (f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->mapped x ->P x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->P y.
Proof.
intros K M I Enter Run;pose proof(proj1 I)as Ev;pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(en:=set_locals ls(dec_clock x))in*.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YdEJ en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
apply(YFL x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:Yft(Yh guestFn_charge_gas)en addr).
{ apply(YCX(Yh guestFn_charge_gas)en ev(YdB[]) [64;184]addr(proj1 M)Ev(Yz5[]0 eq_refl) (Yxj[]_ eq_refl)eq_refl).
intros i In;apply(Yi5c addr i Low);cbn in In;intuition lia. }
exact(YhE(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)QVd.charge_lookup Found)as ->.
pose proof(YfXq en y _(proj1 M)Run)as G.
apply(YFL x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A&K&W).
apply(YHG en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(Yi5c addr i Low);cbn in In;intuition lia.
Qed.
End Sender.
End QXn.
Module QxL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnC Qlz QbWk QZ QT Qaa Qao QaN QaI Qb9 QbA QVd QQ QXn Q3F QJ Qaj QaK Qnl QaQ QN Qadk Qds Qae Qak Qa0 Qcs Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
  Definition Yi5f {F}(s t:state 64 F) (ev:word 64):=memaddrs t=memaddrs s/\be t=be s/\ (forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory t a=memory s a).
Lemma YOK {F}(s t:state 64 F)ev:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yi5f s t ev.
Proof.
intros E D B;refine(conj D(conj B(conj _ _))).
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
Qed.
Lemma Y37 {F}(s t u:state 64 F)ev:Yi5f s t ev ->Yi5f t u ev ->Yi5f s u ev.
Proof.
intros(D&B&K&W)(D' &B' &K' &W').
refine(conj(eq_trans D' D)(conj(eq_trans B' B)(conj _ _))).
- intros k In;exact(eq_trans(K' k In)(K k In)).
- intros k In;exact(eq_trans(W' k In)(W k In)).
Qed.
Theorem Yi5g {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(hp&old&fresh&warm&Hp&Al&Lim&O1&O2&O3&O4&O5&Bs&Ts&Rb&Rt&Rm&G&Nd&Own)Dom Be Keys Keep.
assert(SS:w2n Yy=scratchStart)by(reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp)as Hd.
exists hp,old,fresh,warm;split;[unfold Yn;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(Yf0U s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(Yf0V s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf0V s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf0V s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.
Lemma YC3(s t:S)ev bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yi5f s t ev ->Ymq s t ev msg/\Yfm s t bs tx msg fence first.
Proof.
intros(hp&_&_&_&_&_&Hi&_&_&_&Msg&Fit&_)(D&B&K&W).
split.
- split;[unfold Yl;apply W;left|intros a A;exact(W a(or_intror A))].
refine(N.le_trans _ _ _ _ Hi);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros owns R;exists owns;split;[exact(Yi5g s t bs tx msg fence first owns R D B K(fun a A=>W a(or_introl A)))|auto].
Qed.
Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi5h a i:w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->i<280 ->a<>(ev+n2w i)%w.
Proof. intros[L|H]Fit;[apply(Yi5c ev Fe a i L);lia|exact(YdDm ev a i H Fit)]. Qed.
Lemma Yi5i(x y:state 64 F)a e:Ywn[72;184]a e=true ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->evaluate(panLang.Store a e,x)=(None,y) ->Yi5f x y ev.
Proof.
intros Sq Ev Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj D(conj B(conj _ _)));try assumption;try solve[rewrite(proj2(Ybm _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run))).
apply(Yi5h addr i Low);cbn in In;intuition lia.
Qed.
Lemma Yi5j(x y:state 64 F)f args p ls rt rv: (f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->Yi5f x y ev.
Proof.
intros K M Ev Enter Run;pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(en:=set_locals ls(dec_clock x))in*.
destruct K as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
pose proof(YdEJ en y _ _(or_intror eq_refl)(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:Yft(Yh guestFn_charge_gas)en addr).
{ apply(YCX(Yh guestFn_charge_gas)en ev(YdB[]) [64;184]addr(proj1 M)Ev(Yz5[]0 eq_refl) (Yxj[]_ eq_refl)eq_refl).
intros i In;apply(Yi5h addr i Low);cbn in In;intuition lia. }
exact(YhE(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ y Run).
- pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)QVd.charge_lookup Found)as ->.
pose proof(YfXq en y _(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A&K&W).
apply(YHG en y ev _ _ _(proj1 M)Ev A K W charge_cw Run addr).
intros i In;apply(Yi5h addr i Low);cbn in In;intuition lia.
Qed.
End Writes.
End QxL.
Module QcLp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLM Qbw QFV QUx QgL QGM Qb3 QT QU QcLb Q9p Qaa QaG Qsr QQ QxL QXn Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Yi5k input ctxt s0 k lower(s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->Yi5E s ->QJ.entry_call s(strlit "is_account_alive")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->Yi5E(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Floor&Ix&Created&K&Order&ev&Fr&Ev) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4v input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor Order(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&_).
pose proof(Yci en z bs tx msg fence first ca Pass(Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Yci z q bs tx msg fence first ca(Ya4 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order _))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- exists ev;split;[exact Fr|].
change(YF z ev);unfold YF.
rewrite(Y77 en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
Qed.
Lemma Yi5l(s t:S)ev:Yi5E s ->YF s ev ->gas_step s t ev ->Y1D s t ->Yi5E t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Floor&Ix&Created&K&Order&child&Fr&Ev)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi5f s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YC3 s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj _(conj(YTX s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- exists ev;split;[exact Fr|unfold YF;rewrite G;exact Act].
Qed.
End QcLp.
Module QcLq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFV QUx QGM Q9p QaG QQ Qbd Qkm Qaq QjN QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition Yi5m ev(p:prog 64):=forall(s x:S)site args,mapped s ->YF s ev ->lreach p s site x ->YN site(strlit "account_deployable")args ->gas_step s x ev/\Y1D s x/\args=QUx.Yo3.
Lemma Yi5n ev k sh e q:~YgYz k ->Yi5m ev q ->Yi5m ev(Dec k sh e q).
Proof.
intros Ne Q s x site args M Act Route Here.
destruct(YmG _ _ _ _ _ _ _ Route)as[[->_]|(v&_&_&Rest)];[contradiction|].
destruct(Q(set_var k v s)x site args M Act Rest Here)as(G&L&A).
split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.
Lemma Yi5o ev p q:YgZ2 ev p ->hasc(strlit "account_deployable")p=false ->Yi5m ev q ->Yi5m ev(Seq p q).
Proof.
intros Gas Free Q s x site args M Act Route Here.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(u&Run&Rest)]];[contradiction| |].
- exfalso;exact(YfU _ _ _ _ _ _ L Here Free).
- destruct(Gas s u None M Act(or_introl eq_refl)Run)as(G&Loc).
assert(Au:YF u ev)by(unfold YF;rewrite(proj1 G);exact Act).
destruct(Q u x site args(YI _ _ _ _ Run M)Au Rest Here)as(H&L&E).
exact(conj(YgZ1 _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))E)).
Qed.
Theorem Yi5p ev:Yi5m ev Yi5H.
Proof.
apply Yi5n;[unfold YgYz;intros[H|H];discriminate H|].
apply Yi5o.
- apply gas_if,YgZ6;[apply YgZ4;unfold YgYz;intros[H|H];discriminate H|apply YgZ3].
- vm_compute;reflexivity.
- apply Yi5n;[unfold YgYz;intros[H|H];discriminate H|].
apply Yi5n;[unfold YgYz;intros[H|H];discriminate H|].
apply Yi5o;[apply YgZ5;vm_compute;reflexivity|vm_compute;reflexivity|].
change(Yi5m ev(DecCall(strlit "deployable")One(strlit "account_deployable")QUx.Yo3 panLang.Skip)).
intros s x site args M Act Route Here.
destruct(Ygc _ _ _ _ _ _ _ _ Route)as[(-> & ->)|(b&l&ty&val&z&_&_&_&_&Rest)].
+split;[split;[reflexivity|split;[reflexivity|split;[reflexivity|auto]]]|split;[unfold Y1D;intros;reflexivity|exact(eq_sym(proj2 Here))]].
+exfalso;exact(YfU _ _ _ _ _ _ Rest Here eq_refl).
Qed.
End QcLq.
Module QcLr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbcC QUx QT QcLp Qky QcLf QcLg QcLO QcLq Q9p Q5Y QaF Qbo QQ QbM Qac Qai Qkm QJ QjN QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Yi5q input ctxt s0 k lower(a u s:S)ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhs s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->Yi5D s ev ->YVk(before_mark gc_m2 Yhs)s(strlit "account_deployable")deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq YuG YXT)s site x)in Route.
destruct(YeE _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YfU _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUx.Yo3 Yi5H)w site x)in L.
destruct(Ygc _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&z&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYU,YgYY in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(Yi5k input ctxt s0 k lower w z b l ty val D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M) (Yi5F s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in*.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &_&_&_&_&_&child&_&Active).
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5p child q x site args Mq Active Rest Here)as(G&Names& ->).
apply Yi54.
exact(Yi5G x(strlit "account_deployable")p ls rt(Yh guestFn_account_deployable)Mx(Yi5l q x child Post Active G Names)ltac:(vm_compute;reflexivity)Enter).
Qed.
End QcLr.
Module QTM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QnC QaC Q0p QuQ Q3q QbWk QbON QdA Qbc2 Qbc3 QKN Q4l Qbl QZ QT QU Qaa Qao QaG Qgo QaL QsF QQ QeY Qbh Qac QSp QbG Qaq QJ Qab Qaj Qcy Q3H Qaj4 QaK QN Qau QaT Qae QbC Qa0 QcN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi5r {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yd7 s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->Yem s bs tx key.
Proof.
intros((hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds) &_& (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbC;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaV s base)specs items ->List.In spec specs ->Yao s base(record_offset spec)(Yq q) ->YaR s hp q ->Yau q=20 ->Y93 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybq s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya9 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaJ])old YaJ b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YeZ s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeZ t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I&O)E D B;exact(conj(Yi1 s t bs pl rows n bo arr tx log builder msg fence first I E D B)(Ydda s t bs msg E O)).
Qed.
Lemma Yi5s(s:S):ga_rt s ->Y8L s.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&R&K&A).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact(conj R(conj(or_introl K)A)).
Qed.
Lemma YMa op(s h pre:S)ev bs pl rows n bo arr tx log buf msg fence first:YH ev ->Yj h=Yj s ->Yam s bs pl rows n bo arr tx log buf msg fence first ->YcC bs tx msg fence first s ev ->(op=241 ->Ymq s pre ev msg) -> (forall pm addr,Yl s ev 112=panSem.Word pm ->Yl s pm 32=panSem.Word addr ->Yct bs tx msg fence first s addr ->Yct bs tx msg fence first pre addr) ->exists pm addr,Yl h ev 112=panSem.Word pm/\ YfyU ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl pre pm 32=panSem.Word addr) /\ Yct bs tx msg fence first pre addr.
Proof.
intros(Lo&Hi&_)E Tables(pm&addr&Ptr&Field&Key&Loc)Cells Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:op=241 ->Yl pre pm 32=Yl s pm 32).
{ intro Call;destruct(Cells Call)as(Low&High);destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold Yl in*;rewrite(f_equal memory E:memory h=memory s).
refine(conj Ptr(conj _(conj Field(conj(fun E=>eq_trans(Cell E)Field) (Pass pm addr Ptr Field Key))))).
destruct Loc as[->|Top].
- pose proof(Tables)as(hp&_&_&_&_&_&Hp&_&_&_&Msg&Fit&_).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yo;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Slot,Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply YdDm;lia|right;lia].
Qed.
Lemma Yi5t op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeI op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd7 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yl h ev 112=panSem.Word pm/\ YfyU ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl x pm 32=panSem.Word addr) /\ Yct bs tx msg fence first x addr) ->exists addr,Yct bs tx msg fence first x addr/\Ya(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_)Ix(pm&addr&Ptr&Safe&Old&New&Key).
pose proof(binding_spine_path sender_site YgRq sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgXp h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeI op)=Some args).
{ rewrite(YgXv _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YVv]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YVv in Av;cbn[eval]in Av;rewrite(Ybg _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
specialize(New eq_refl);unfold Yl in New;rewrite New in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
exists addr;split;[exact Key|].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
Lemma Yi5u op(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeI op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd7 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yl h ev 112=panSem.Word pm/\ YfyU ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl x pm 32=panSem.Word addr) /\ Yct bs tx msg fence first x addr) ->Y8L(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5t op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5r x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YTo x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Arg.
Qed.
End QTM.
Module QcLs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZ QT QDD Qaa Qao Qb9 QbA QaG QgY QaU QQ QxL Q2k QlM QJ QN Qe7 Qcs.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Definition creation_cells {F}(x z:state 64 F)ev:=Yi5f x z ev/\Yl z ev 112=Yl x ev 112.
Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi5v i:i<280 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma creation_pop(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yah rr ->creation_cells x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter QDD.YeVe)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YDN en ev 16 M Fe E ltac:(lia)eq_refl)as(sp&Read).
destruct(YFQ en z ev sp v E Read Body)as(G&_&W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yl;apply W;apply Yi5v;lia].
+rewrite G;auto.
+intros a Low;apply W;apply(Yi5h ev Fe a 16 Low);lia.
- pose proof(YQX en z tag ex(proj1 M)Body)as Eq.
split;[exact(YOK x z ev Eq D B)|unfold Yl;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.
Lemma creation_charge(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yah rr ->creation_cells x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(YbNh(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YOK x z ev Eq D B)|unfold Yl;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(Yi5j ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in*.
unfold Yl;set(addr:=(ev+n2w 112)%w).
assert(Safe:Yft(Yh guestFn_charge_gas)en addr).
{ apply(YCX(Yh guestFn_charge_gas)en ev(YdB[]) [64;184]addr(proj1 M)Ev(Yz5[]0 eq_refl) (Yxj[]_ eq_refl)eq_refl).
intros i In;apply Yi5v;cbn in In;intuition lia. }
exact(YhE(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
End QcLs.
Module QcLt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnC QB3 Qbc4 Qbuh Qcx Q4l Qq0 QNz QBj QZ QT QcLs QkX QiH Qaa Qao Qbo QaG Qzn QTX QaU Q49 Qqh QAe QQ Qff QhK Qac QxL Qaq QJ Qaj QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma Yi5w {F}(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->creation_cells x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
- refine(conj D(conj B(conj _ _))).
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdDm;lia|apply YdDm;lia].
- unfold Yl;apply High;try(apply(Yi5v ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi5x {F}(x y z:state 64 F)ev:creation_cells x y ev ->creation_cells y z ev ->creation_cells x z ev.
Proof. intros(A&B)(C&D);exact(conj(Y37 x y z ev A C)(eq_trans D B)). Qed.
Definition Yi5y f:=YhC4 f||bool_decide(f=strlit "extend_memory").
Definition Yi5z:=before_mark account_mark(creation_prefix false).
Example account_initial_checked:Yjp(fun _=>false)(effect_function Yi5y 5)Yi5z=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi60 {F}(start e y:state 64 F)ev rec:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->evaluate(Yi5z,e)=(None,y) ->creation_cells e y ev/\rjbL e ev rec y.
Proof.
intros Cs Root M Fe Gap Ie Run.
set(o:=e).
set(Q:=fun x=>rjbL e ev rec x/\creation_cells e x ev).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E D B(I&L);split;[exact(rjbL_data e x z ev rec E I)|].
apply(Yi5x e x z ev L);split;[exact(YOK x z ev E D B)|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]. }
assert(I0:Q e)by exact(conj Ie(conj(YOK e e ev eq_refl eq_refl eq_refl)eq_refl)).
enough(Post:Q y)by exact(conj(proj2 Post)(proj1 Post)).
refine(YBB Yi5z e Q T _(YpZ _ _ Q T Yi5y _ M 5)M(fun _=>false)_ _ account_initial_checked e None y(reached_root _ _)I0 Run Logic.I).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(YgX account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)e)At Here)as(q&A&Hq).
destruct(YgX YjF _ _ _ _ _ _ _ _ Root A Hq)as(w&V&Hw).
split;[exact(YGN start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)|].
exact(Yi5x e x z ev Len(Yi5w start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)). }
unfold YhC4 in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkT _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(Yi5x e x z ev Len(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkT _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(Yi5x e x z ev Len(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros;discriminate.
Qed.
Lemma Yi61 {F}(start e x:state 64 F)ev rec site args:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->rjbL e ev rec e ->reached(creation_prefix false)e site x ->YN site(strlit "get_account")args ->creation_cells e x ev/\YF x ev.
Proof.
intros C Reach M Fe Gap I At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Q4l.binding_spine_path account_mark YgXy YPi _(proj1 YgXz)e x site(proj1 M)At Site)as Path.
destruct(YfM _ _ _ _ _ Path)as(t&Run&Same).
destruct(Yi60 start e t ev rec C Reach M Fe Gap I Run)as(Fx& ((Sx&_) &_)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
- apply(Yi5x e t x ev Fx);split.
+refine(YOK t x ev(eq_sym Same)_ _).
*rewrite D,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
*rewrite B;exact(QTX.reached_byte_order _ _ _ _ At).
+unfold Yl;rewrite(f_equal fst Same:memory t=memory x);reflexivity.
- unfold YF;rewrite<-(f_equal snd Same:globals t=globals x);exact(proj1(proj1 Sx)).
Qed.
End QcLt.
Module QcLu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QbWk QdA Qbc3 Q4l QT Qao Qgo QQ QSp Qaq QJ Qab Q3H QN Qau QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QTM QcLt Qbfx QB3 QXn QxL Qqh QG.
Lemma Yi62(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->Yd7 h bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first h ev ->reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8L(set_locals ls(dec_clock x)).
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter.
destruct(Yi61 start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YC3 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YMa 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymo bs tx msg fence first h x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(Yghn h x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5r x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(YTo x en _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ix)eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Addr.
Qed.
End QcLu.
Module QcLv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT Qaa QeG Qab Qbi QaK QN Qat Qau QaT Qae QbC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import QkJ Qfk QcN Qcy Qb9F Qv8 Qa8.
Definition Yi63 {F}(s t:state 64 F)msg:=Ykx s msg 152 ->Ykx t msg 152.
Lemma Y6Z {F}(s t:state 64 F)msg:Yj t=Yj s ->Yi63 s t msg.
Proof.
intros Frame L hp Ptr.
destruct(L hp ltac:(change(Yn(Yj s)hp);rewrite<-Frame;exact Ptr))as(r&Cell&Row).
exists r;split.
- exact(eq_trans(f_equal(fun x=>Yl x msg 152)Frame)Cell).
- exact(Yij s t hp r(f_equal memory Frame)(f_equal memaddrs Frame)(f_equal be Frame)Row).
Qed.
  Lemma Yi64 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yam t bs pl rows n bo arr tx log builder msg fence first ->memaddrs t=memaddrs s ->be t=be s ->Yl t msg 152=Yl s msg 152 -> (forall r b len a,List.In r warm ->YV r b len ->YC b len a ->memory t a=memory s a) ->Yi63 s t msg.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&_&_&Warm&Gr&_) (top&os&fs&ws&P&_&_&_&_&_&_&_&_&_&_&_&Ws&G&_)D B Field Keep Init h Ptr.
pose proof(Ydf t h top Ptr P)as Eq;subst top.
destruct(Init hp H)as(r&S&Tr).
destruct(Ybq _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pr&q&po&Eq& (_&Slot) &_).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
change(Yl s msg 152=Word(Yq q))in Slot;rewrite S in Slot;injection Slot as Same.
pose proof(Ya9 s hp hp r q(proj1 Tr)(proj1(proj1 Gr q I))Same)as Id;subst q.
pose proof(YeU s t hp r Tr D B(fun b len a=>Keep r b len a Iq))as Post.
destruct(Ybq _ _ _ _(Build_record_table 152 20 24 4)Ws(or_introl eq_refl))as(pre&item&rest&E& (_&Cell) &_).
change(Yl t msg 152=Word(Yq item))in Cell;rewrite Field,S in Cell;injection Cell as Adr.
assert(It:List.In item((os++fs)++ws))by(apply in_or_app;right;rewrite E;apply in_elt).
pose proof(proj1(proj1 G item It))as Ready.
pose proof(Ya9 t hp h r item(proj1 Post)Ready Adr)as Id;subst item.
exists r;exact(conj(eq_trans Field S)(conj Ready(proj2 Post))).
Qed.
Lemma Yi65 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi63 s t msg.
Proof.
intros(h&old&fresh&warm&L)T Ptr D B K.
pose proof(Ydf s hp h Ptr(proj1 L))as Eq;subst h.
refine(Yi64 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L T D B _ _).
- destruct L as(_&_&_&BT&TF&FM&Top&Fit&_).
unfold Yl;apply K;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros r b len a I Seg Cell.
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&G&_).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp _ r b len G Ir Seg)as Low.
destruct(proj1(proj1 G r Ir))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YC in Cell;apply K;lia.
Qed.
End QcLv.
Module QcLw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QeF QaC Qbl QZ QT QU QqS Qaa QaL QeG QQ Qab QsM Qbi QaK QN Qat Qau QaT Qae QbC Qa0 QcLv Qb8c Qa8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition Yi66 {F}(s t:state 64 F)(tx msg:word 64):= (forall off,off+8<=176 ->Yl t msg off=Yl s msg off) /\Yi63 s t msg.
Lemma Yi67 {F}(s t:state 64 F)tx msg:Yj t=Yj s ->Yi66 s t tx msg.
Proof. intros Eq;split;[|exact(Y6Z s t msg Eq)]. intros off _;exact(f_equal(fun x=>Yl x msg off)Eq). Qed.
Lemma Yi68 {F}(s u t:state 64 F)tx msg:Yi66 s u tx msg ->Yi66 u t tx msg ->Yi66 s t tx msg.
Proof. intros(A&L)(B&R);split;[|exact(fun H=>R(L H))]. intros off I;exact(eq_trans(B off I)(A off I)). Qed.
Lemma Yi69 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi66 s t tx msg.
Proof.
intros R0 R1 H0 D B K;split;[revert R0 R1 H0 D B K|exact(Yi65 s t bs pl rows n bo arr tx log builder msg fence first hp R0 R1 H0 D B K)].
intros(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_&_&_&Tx&_&G&_)R Ptr Dom Byte Keep.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
intros off Fit0;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yi6A {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yam t bs pl rows n bo arr tx log builder msg fence first -> (List.In item old \/exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\ List.In item fresh/\Yao s tx(record_offset spec)(Yq item)) ->mapped s ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "t")(Yq item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->Yi66 s t tx msg.
Proof.
intro Layout;pose proof Layout as(H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
intros Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|(spec&_&_&I&_)];apply in_or_app;left;apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Re:Ybi en hp item).
{ pose proof(Ylx s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(Yla en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YC b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YfK _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
assert(Fields:forall off,off+8<=176 ->Yl t msg off=Yl s msg off).
{ intros off Bound;unfold Yl;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Fields|].
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Yi64 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout Post _ _(Fields 152 ltac:(lia))_).
- change(memaddrs(Yj t)=memaddrs(Yj s));rewrite Exit,<-Entry;exact D.
- change(be(Yj t)=be(Yj s));rewrite Exit,<-Entry;exact B.
- intros q b len a Iq Seg Cell.
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;now right).
assert(Ne:Yq item<>Yq q).
{ refine(Yf0a(old++fresh)warm item q ND _ Iq).
destruct Where as[Old|(spec&_&_&J&_)];apply in_or_app;auto. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YfK _ _)Peer b len Seg)Cell).
Qed.
Lemma Yi6B {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset spec)name,s)=(None,t) ->Yi66 s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post Member Off M A Run.
pose proof Lay as(_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot A Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(Yi6A s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret Lay Post _ M Entry Exit T K V Body).
right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.
Lemma Yi6C {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yi66 s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post M Run.
pose proof Lay as(_&_&_&_&_&_&_&_&BG&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
refine(Yi6A s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End QcLw.
Module QcLx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QjI Qxx QeF QaD QgL QbYT QFG QbNM QdA QbZI QFl Qb3 Qbhx QbcE Q0n QcX Qas QT QU QcLw Qan Q7s Qah Q1u Qg2 Qgo QSQ QtD QQ QbM Qa9 QtS Qn9 QQf Qb9j Qac Qai Qj9 QJ QajH Qeh QgT Qab QnN QY Qbi QaK QQ8 QN QG Qay QaT Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import SourceSemantics Parameters.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Definition Yi6D(s t:state 64 F):=RM t/\Yi66 s t tx msg.
Lemma Yi6E(s t:state 64 F):RM s ->Yj t=Yj s ->Yi6D s t.
Proof. intros R E;exact(conj(proj1(Yfvr bs pl rows n bo arr tx log builder msg fence first s t R E))(Yi67 s t tx msg E)). Qed.
Lemma Yi6F(s u t:state 64 F):Yi6D s u ->Yi6D u t ->Yi6D s t.
Proof. intros(_&A)(B&C);exact(conj B(Yi68 s u t tx msg A C)). Qed.
Lemma Yi6G(s t:state 64 F)hp:RM s ->RM t ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yi6D s t.
Proof. intros A B H D E Keep;exact(conj B(Yi69 s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma Yi6H phase(s t:state 64 F)key:RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->Yi6D s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(Yfvu bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T&_) &K).
split;[split;[exact T|]|exact K].
exact(Yi6B s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=Yi6D.
Local Abbreviation Move:=Yi6E.
Local Abbreviation Join:=Yi6F.
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.
Lemma Yi6I(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqm _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(YiX s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Yda1 mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydaa mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(conj Tz(Yi6C mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.
Lemma Yi6J(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YnI(Yh guestFn_get_account_optional)).
destruct(YaE(Yec 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yi6H true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(Y1Y s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YEP s u key Addr Mark)as Au.
destruct(Yzc _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(Yi6H false mark marked key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(Y1Y mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiX u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yi6I marked last key value AtBlock(proj1 C)BlockZ(YEP mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.
Theorem Yi6K input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yi6D bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YNW input ctxt initial k(Yh guestFn_get_account)s s t ret(Yi6D bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(Yi6E bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Yi6F bs pl rows n bo arr tx log builder msg fence first s u v A(Yi6E bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Yi6F bs pl rows n bo arr tx log builder msg fence first s u v A(Yi6G bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(Yi6F bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(Yi6J bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _ en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp) (YiX s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(Yi6G bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
Theorem Yi6L input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yi6D bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=Yi6D bs pl rows n bo arr tx log builder msg fence first).
pose proof(@Yi6F HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(YgYg bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(Yi6E bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(Yi6E bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I(conj T(Yi6B x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl) (or_introl eq_refl)Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(conj T(Yi6C x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(Yi6G bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
Theorem Yi6M input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->Yb2 s bs tx ->Yal bs tx ->Ya s(strlit "addr")target ->Ycj s bs tx msg fence first target ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Ygb t tx buf/\Yb2 t bs tx/\ Ycb s t bs tx msg fence first/\Yi66 s t tx msg.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Ygb u tx buf/\Yb2 u bs tx/\ Ycb s u bs tx msg fence first/\Yi66 s u tx msg).
change(R t).
refine(YNW input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _) (conj Tables(conj C(conj Idx(conj(fun _ V=>V)(Yi67 s s tx msg eq_refl)))))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu&Own&Rec).
exact(conj(Ycs u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru) (conj(YjJ u v _ _ E Cu)(conj(Yd1 u v _ _ E Iu) (conj(fun X H=>Ya4 u v bs tx msg fence first E X(Own X H)) (Yi68 s u v tx msg Rec(Yi67 u v tx msg E)))))).
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu&Own&Rec)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yn in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YJu u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(Yda4 u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+split;[exact(Ydbi u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF)) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))|].
split;[intros X H;exact(proj1(Yxh u v bs tx msg fence first hp next HF X(Own X H)))|].
exact(Yi68 s u v tx msg Rec(Yi69 u v bs pl rows n bo arr tx log builder msg fence first hp Ru(YJu u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)Hb(table_memory_domain _ _ _ _ HF) (table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros en last v Reach Eq AddrP(Re&Ce&Ie&Own&Rec)OptRun.
pose proof(Ya8 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
pose proof(QY.reached_trans _ _ _ _ _ _ At Reach)as Site.
destruct(YlY en bs tx msg fence first target(Yci s en _ _ _ _ _ _ Own Mode)Ie)as(Tx&Bl).
destruct(Ygnb input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D Site U P ltac:(lia)Sponge ltac:(unfold Yal in Order;lia) (conj Re(conj Ce Ie))Tx Bl(AddrP target Addr)OptRun)as(Rl&Cl&Il).
refine(conj Rl(conj Cl(conj Il(conj _ _)))).
+intros X H;exact(YgYn input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re X(Own X H)).
+exact(Yi68 s en last tx msg Rec(proj2(Yi6L input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yi6N input ctxt initial k(c z:S)key lower bs pl rows n bo arr tx log builder msg fence first v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot(Yh guestFn_get_account)c ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->Yd7 c bs pl rows n bo arr tx log builder msg fence first ->Ya c(strlit "addr")key ->Yct bs tx msg fence first c key ->w2n YG<=w2n bs ->Yal bs tx ->evaluate(Yh guestFn_get_account,c)=(Some(panSem.Return v),z) ->lower<=clock z ->Ycb c z bs tx msg fence first/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first/\Yi66 c z tx msg.
Proof.
intros D boot Into U P Ic Addr Key Floor Order Call Time.
destruct Key as[Key|Created].
2:{ destruct(Yi6M input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first D Into U P Time Floor(proj1 Ic)(proj1(proj2 Ic))(proj2(proj2 Ic))Order Addr Created Call)as(Post&Cache&Ix&Pass&Records).
exact(conj Pass(conj(conj Post(conj Cache Ix))Records)). }
assert(Mode:Yem c bs tx key).
{ destruct Key as[Low|Hi];[exact(YpS c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R&Cache&Ix).
destruct(Ygr c bs tx key Ix Mode)as(Tx0&Bl0).
split.
{ intros owns X;exact(proj1(YgSp input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first D Into U P Call Time Floor key Tx0 Bl0 Addr R owns X)). }
split;[exact(Y5D input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first D Into U P Time Floor R Cache Ix Order Addr Mode Call)|].
exact(proj2(Yi6K input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first D Into U P Call Time Floor key Tx0 Bl0 Addr R)).
Qed.
End QcLx.
Module QcLy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QTy QdA Qb3 QZ QcLs Qv8 Qan Qaa Qao QaG Qgo Qaki Qsr Qlb QeG QxL QXn Qab QN Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section Live.
Context(ev bs pl rows n bo arr tx log msg fence first:word 64).
Definition Yi6O builder(x:S):=Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ YcC bs tx msg fence first x ev.
Lemma Yi6P builder(x z:S):Yj z=Yj x ->Yi6O builder x ->Yi6O builder z.
Proof.
intros E(I&T).
exact(conj(YfE x z _ _ _ _ _ _ _ _ _ _ _ _ E I) (YfA bs tx msg fence first x z ev E T)).
Qed.
Lemma Yi6Q builder(x z:S):YF x ev ->YF z ev ->creation_cells x z ev ->Yi6O builder x ->Yi6O builder z.
Proof.
intros Ex Ez(Outer&Slot) (Idx&Target).
destruct(YC3 x z ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
exact(conj(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first x z(conj Ex Idx)Keys(eq_trans Ez(eq_sym Ex))D B(fun a A=>Writes a(or_introl A)))) (YghS bs tx msg fence first x z ev Pass Cells Slot Target)).
Qed.
Lemma Yi6R builder(x z:S)hp stop:YH ev ->w2n YG<=w2n bs ->fresh_output x z hp stop ->Yi6O builder x ->Yi6O builder z.
Proof.
intros Fr Floor Out((RM&Cache&Idx) &Target).
destruct RM as(h&old&fresh&warm&L).
pose proof(Ydf x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory z a=memory x a).
{ intros a Cell;exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YJm x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (Yt4 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)). }
destruct Out as[H P Al Span G D B W High].
pose proof(G(strlit "bs")ltac:(discriminate))as BG.
pose proof(G(strlit "ts")ltac:(discriminate))as TG.
split.
- split.
+exists stop,old,fresh,warm;exact(YrW x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep).
+exact(YdeY x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L H P(proj1 Span)Cache Idx D B Keep).
- pose proof(Y1N x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B Keep)as Pass.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
refine(YghS bs tx msg fence first x z ev _ _ _ Target).
+intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ A=>A)).
+split.
*pose proof L as(_&_&_&_&_&_&Top&FH&_).
apply Keep;right;right;left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*intros a Above;apply High;lia.
+unfold Yl;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Live.
End QcLy.
Module QcLz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QB3 QgL Qbfx QdA Qb3 QT QU QcLt Qao Qgo Qqh QQ QxL QTM QSp QXn Qaq QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi6S(start h x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->rjbL h ev rec h ->Yd7 h bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first h ev ->reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->let c:=set_locals ls(dec_clock x)in exists key,Ya c(strlit "addr")key/\Yct bs tx msg fence first c key/\YHx true c tx key.
Proof.
intros C Reach M Fr Gap I Idx Target At Here Enter c.
destruct(Yi61 start h x ev rec site args C Reach M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YC3 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(D&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals h)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFL ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys Same D B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YMa 241 h h x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymo bs tx msg fence first h x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(Yghn h x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5r x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
exists addr;split;[exact Addr|split;[|exact(readable_frame true x c tx addr eq_refl Phase)]].
destruct Key as[A|Created];[left;exact A|right].
exact(Yci x c bs tx msg fence first addr(Ya4 x c bs tx msg fence first eq_refl)Created).
Qed.
End QcLz.
Module QcM0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import alist.
Import extra.
Import QbdE QbdF QbdG QbdJ QT QU Qan QaP QeZ Qcr QN QatE Qae Qad.
Import QbdK Qbcu Qbcq QB3 Qbcv QTy Qqh QbO2 QEJ Qwi Qar Qac Qao Qkl QQ QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb6 x Yc1 Yc0 YG).
Definition Yi6T(fn:decl 64):Prop:=forall(e z:S)hp stop ret,mapped e ->Scratch e ->Yn e stop ->aligned 3 stop ->w2n hp+24<=w2n stop ->w2n stop<=w2n Yy ->Ya e(strlit "out")hp ->evaluate(Yh fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.
Theorem Yi6U:Yi6T guestFn_compute_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Room Cap Out Run.
set(frame:=Y8Y(Y23 hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(YgbG e z stop hp Yc1 Yc0 YG ret frame C H Cap Layout Out Fit ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y23 hp a)in A;unfold Y23 in A;lia)ltac:(intros a A D;change(Y23 hp a)in A;unfold Y23 in A;unfold YnO in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygb9 e z _ stop _(or_introl eq_refl)C H Ptr Run)|].
change(forall a,Y23 hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YG<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold Y23 in Keep;change(w2n Yy)with scratchStart in*;intros;apply Keep;lia.
Qed.
Theorem Yi6V:Yi6T guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Room Cap Out Run.
set(frame:=Y8Y(Y23 hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(YgbV e z stop hp Yc1 Yc0 YG ret frame C H Cap Layout Out Fit ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y23 hp a)in A;unfold Y23 in A;lia)ltac:(intros a A D;change(Y23 hp a)in A;unfold Y23 in A;unfold YnO in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygb9 e z _ stop _(or_intror eq_refl)C H Ptr Run)|].
change(forall a,Y23 hp a ->memory z a=memory e a)in Keep.
assert(Small:w2n YG<=scratchStart)by(vm_compute;discriminate).
split;intros a;unfold Y23 in Keep;change(w2n Yy)with scratchStart in*;intros;apply Keep;lia.
Qed.
Lemma Yi6W {F}(x y o:state 64 F)ev rec hp stop:YH ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros Fe Gap HF(Banks&Buffer&fp0&fp&sp& (Hp&Fp&Sp) &L&H&A&B&C&Al&Af&As0).
pose proof(fresh_globals _ _ _ _ HF)as G;pose proof(fresh_high _ _ _ _ HF)as Hi.
pose proof(fresh_old _ _ _ _ HF)as Hb;unfold Yn in Hb;rewrite Hp in Hb;injection Hb as<-.
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k I;apply G;cbn[frame_keys map List.In]in I;repeat destruct I as[<-|I];try discriminate 1;contradiction. }
destruct(Yfq x ev rec(proj1 Banks))as(ptr&_&Lo&Hr).
destruct(YDs o x y ev rec Fe Gap Keys(fun a Ha=>Hi a ltac:(lia))Banks Buffer)as(W&Buf).
split;[exact W|split;[exact Buf|]].
exists stop,fp,sp;split.
- split;[exact(fresh_new _ _ _ _ HF)|];rewrite(G(strlit "frame_mem_ptr"))by discriminate 1;rewrite(G(strlit "scratch_ptr"))by discriminate 1;auto.
- pose proof(fresh_span _ _ _ _ HF)as Span;change(w2n Yy)with scratchStart in Span.
unfold YbA;split;[lia|split;[lia|exact(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ HF)(conj Af As0)))))]].
Qed.
Lemma Yi6X(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y6g(creation_prefix second)h(rjbL h ev rec).
Proof.
intros M Layout Fe Gap.
apply YgaF;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(Yi6W x z h ev rec hp(Yab hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygb3 h en second _ M Layout Visit)as ScratchE.
destruct(YgaI en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(YgaG x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn e(Yab hp size)).
{ change(Yn en(Yab hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgaH e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6U e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6V e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End QcM0.
Module QcM1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcp QB3 QBj QcLt Qff QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
  Definition fills_output(k:mlstring) (size:word 64)f(args:list(exp 64)):bool:=match args with|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32") |[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address") |[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address") |_=>false end.
Definition output_pair k size f args tail:prog 64:=DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).
Definition Yi6Y(second:bool)f:=Yi5y f||(negb second&&bool_decide(f=strlit "get_account")).
Fixpoint sender_pair second(fuel:nat) (q:prog 64):bool:=match fuel,q with|S n,DecCall k One g[panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>bool_decide(g=strlit "alloc") &&fills_output k size f args&&Yjp(sender_pair second n)(effect_function(Yi6Y second)5)tail|_,_=>false end.
Lemma Yi6Z second n q:sender_pair second n q=true ->exists fuel k size f args tail,n=S fuel/\q=output_pair k size f args tail/\ fills_output k size f args=true/\ Yjp(sender_pair second fuel)(effect_function(Yi6Y second)5)tail=true.
Proof.
destruct n as[|n];cbn[sender_pair];intros H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End QcM1.
Module QcM2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnC Qq0 QZ QT QiH QDD Qaa Qao Qb9 QbA QaG Qzn QgY QaU Qqh QQ QhK QxL Q2k QlM Qaq QJ QN QG Qe7 Qak Qcs.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Definition Yi6a {F}(x z:state 64 F)ev:=Yi5f x z ev/\Yl z ev 168=Yl x ev 168.
Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:YH ev.
Lemma Yi6b i:i<280 ->i<>168 ->(ev+n2w 168)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal(@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yi6c(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yah rr ->Yi6a x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter QDD.YeVe)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(YDN en ev 16 M Fe E ltac:(lia)eq_refl)as(sp&Read).
destruct(YFQ en z ev sp v E Read Body)as(G&_&W).
split;[refine(conj D(conj B(conj _ _)))|unfold Yl;apply W;apply Yi6b;lia].
+rewrite G;auto.
+intros a Low;apply W;apply(Yi5h ev Fe a 16 Low);lia.
- pose proof(YQX en z tag ex(proj1 M)Body)as Eq.
split;[exact(YOK x z ev Eq D B)|unfold Yl;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.
Lemma Yi6d(x z:state 64 F)args p ls rt rr:mapped x ->YF x ev ->QJ.entry_call x(strlit "charge_gas")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->Yah rr ->Yi6a x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
pose proof(YbNh(set_locals ls(dec_clock x))z tag ex(proj1 M)Body)as Eq.
split;[exact(YOK x z ev Eq D B)|unfold Yl;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(Yi5j ev Fe x z _ args p ls rt v(or_introl eq_refl)M Ev Enter Body)|].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in*.
unfold Yl;set(addr:=(ev+n2w 168)%w).
assert(Safe:Yft(Yh guestFn_charge_gas)en addr).
{ apply(YCX(Yh guestFn_charge_gas)en ev(YdB[]) [64;184]addr(proj1 M)Ev(Yz5[]0 eq_refl) (Yxj[]_ eq_refl)eq_refl).
intros i In;apply Yi6b;cbn in In;intuition lia. }
exact(YhE(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Body).
Qed.
End Writes.
Lemma Yi6e {F}(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yi6a x z ev.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(_&_&_&Keys&High&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
- refine(conj D(conj B(conj _ _))).
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros a[L|H];[exact(Low a L)|].
apply High;[lia|apply YdDm;lia|apply YdDm;lia].
- unfold Yl;apply High;try(apply(Yi6b ev Fe);lia).
pose proof(proj1(proj2 Fe))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcM2.
Module QcM3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import alist.
Import extra.
Import QbdE QB3 Qbuh QTy Qbcv Qbcu Qbcq QNz QBj QZ QT QcLs QcLt QcM0 QcLy QcM1 QkX Qan Qao Qcr Q49 Qqh QAe QQ Qff Qac QxL Qaq QJ QbD Qaj QN Qaa Qv8 QcM2 QG Qae Qad QcLv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Scan.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Definition sender_scan builder(x:S):=rjbL e ev rec x/\Yi6O ev bs pl rows n bo arr tx log msg fence first builder x/\ Yl x ev 168=Yl e ev 168/\Yl x msg 152=Yl e msg 152/\Yi63 e x msg.
Lemma Yi6f builder(x z:S):sender_scan builder x ->rjbL e ev rec z ->creation_cells x z ev ->Yl z ev 168=Yl x ev 168 ->sender_scan builder z.
Proof.
intros(Ix&L&A&B&Link)Iz C W.
pose proof(Yi6Q ev bs pl rows n bo arr tx log msg fence first builder x z(proj1(proj1(proj1(proj1 Ix)))) (proj1(proj1(proj1(proj1 Iz))))C L)as Post.
refine(conj Iz(conj Post(conj(eq_trans W A)(conj _ _)))).
destruct(proj1(proj1 L))as(hp&old&fresh&warm&H&_&Limit&_&_&_&Top&Fit&_).
change(w2n hp<=scratchStart)in Limit.
- refine(eq_trans _ B);unfold Yl;apply(proj2(proj2(proj2(proj1 C))));left.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros Init;destruct(proj1 C)as(D&Byte&_&Writes).
destruct(proj1(proj1 L))as(hp&old&fresh&warm&H&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
refine(Yi65 x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 L))(proj1(proj1 Post))H D Byte _(Link Init)).
intros q _ U;apply Writes;left;lia.
Qed.
Lemma Yi6g early second p x f args:reached(creation_cut early second)e p x ->YN p f args ->exists site,reached(creation_prefix second)e site x/\YN site f args.
Proof.
destruct early;intros At Here.
- exact(YgX YNr _ _ _ _ _ _ _ _(reached_root _ _)At Here).
- exists p;exact(conj At Here).
Qed.
Lemma Yi6h builder second early:mapped e ->Yb6 e Yc1 Yc0 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Y6g(creation_cut early second)e(sender_scan builder).
Proof.
intros M Layout Floor Fe Gap.
apply YgaF;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as(Ix&Live&A&B0&Link).
refine(conj(Yi6W x z e ev rec hp _ Fe Gap Out Ix) (conj(Yi6R ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)_)).
destruct(proj1(proj1 Live))as(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_).
pose proof(Ydf x hp h P H)as ->.
refine(conj(eq_trans _ A)(conj(eq_trans _ B0)_)).
3:{ intros Init.
pose proof(Yi6R ev bs pl rows n bo arr tx log msg fence first builder x z hp _ Fe Floor Out Live)as Post.
refine(Yi65 x z bs pl rows n bo arr tx log builder msg fence first hp(proj1(proj1 Live))(proj1(proj1 Post))P(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Link Init)).
intros q L U;apply(fresh_low _ _ _ _ Out);lia. }
all:unfold Yl.
- apply(fresh_high _ _ _ _ Out);destruct Fe as(L&R&_).
change(w2n ev+280<=2965299200)in R;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);exact(N.le_trans _ _ _ L(N.le_add_r _ _)).
- apply(fresh_low _ _ _ _ Out);rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygb3 e en second _ M Layout(Yga4 early second e en f args Visit))as ScratchE.
destruct(YgaI en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(YgaG x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yab hp size)).
{ change(Yn en(Yab hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgaH entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6U entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6V entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
Theorem Yi6i builder(start:S) (second early:bool):panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yb6 e Yc1 Yc0 YG -> (second=false ->forall site args,YN site(strlit "get_account")args ->YcR(creation_prefix second)e(sender_scan builder)site(strlit "get_account")args) ->Yej(creation_cut early second)e(sender_scan builder)(creation_cut early second).
Proof.
intros Cs Root M Floor Fe Gap Layout Writers.
pose proof(Yi6h builder second early M Layout Floor Fe Gap)as Pair.
set(o:=e).
set(Q:=sender_scan builder).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E D B I;apply(Yi6f builder x z I);[exact(rjbL_data o x z ev rec E(proj1 I))|split;[exact(YOK x z ev E D B)|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]|unfold Yl;now rewrite(f_equal fst E:memory z=memory x)]).
assert(CheckCut:Yjp(sender_pair second 2)(effect_function(Yi6Y second)5)(creation_cut early second)=true)by(destruct early,second;vm_compute;reflexivity).
enough(Scan:forall depth q,Yjp(sender_pair second depth)(effect_function(Yi6Y second)5)q=true ->Yej(creation_cut early second)e Q q)by exact(Scan _ _ CheckCut).
intros depth;induction depth using lt_wf_ind.
intros stmt Check.
refine(YBB(creation_cut early second)e Q T _(YpZ _ _ Q T(Yi6Y second)_ M 5)M(sender_pair second depth)_ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
apply orb_true_iff in B as[B|Ga].
2:{ apply andb_true_iff in Ga as[Off Name];apply Bool.negb_true_iff in Off;apply bool_decide_spec in Name;subst f.
destruct(Yi6g early second site x _ _ At Here)as(w&V&Hw).
exact(Writers Off w args Hw x p ls rt r0 z V(conj Ix Len)Enter Body Fl). }
apply orb_true_iff in B as[B|Ex].
2:{ apply bool_decide_spec in Ex;subst f.
destruct(Yi6g early second site x _ _ At Here)as(orig&Ro&Co).
destruct(YgX YjF _ _ _ _ _ _ _ _ Root Ro Co)as(w&V&Hw).
refine(Yi6f builder x z(conj Ix Len) (YGN start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)_ _).
2:exact(proj2(Yi6e start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl)).
exact(Yi5w start x z e w ev rec args p ls rt r0 Cs V Hw Mx Fe Gap Ix Enter Body Fl). }
unfold YhC4 in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkT _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi6f builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_charge ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6d ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkT _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
refine(Yi6f builder x z(conj Ix Len)(conj Bz0(conj Bz Az))_ _).
*exact(creation_pop ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl).
*exact(proj2(Yi6c ev Fe x z args p ls rt r0 Mx Ev Enter Body Fl)).
- intros q Sp.
destruct(Yi6Z _ _ _ Sp)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill T(H fuel ltac:(lia)tail Next)).
Qed.
End Scan.
End QcM3.
Module QcM4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QB3 QdA QZ QT QcLu QcLx QcLy QcLz QcM3 Qod Qan QaF Qaa Qao Q49 Qqh QsF QQ Qa9 Qac QSp Qai Qaq QJ QbD QY QN Qkl QG Qak QcLv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yi6j input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->YN site(strlit "get_account")args ->YcR(creation_prefix false)e(sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Here x p ls rt r z At(Ix&Live)Enter Body Fl.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL e ev rec z).
{ refine(Yi42 input ctxt s0 k lower a u e e ev rec YjF(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi62 start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter'). }
split;[exact Iz|].
destruct(Ys8 a u e x z YjF(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6S start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
destruct Live as(Live&Slot&Msg&Links).
destruct(Yi6P ev bs pl rows n bo arr tx log msg fence first builder x c eq_refl Live)as(Ic&Tc).
destruct(Yi6N input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv D Into U P Ic Addr Key Floor Order Body Time)as(Pass&Post&Cells&Linked).
destruct(Yfq x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros q B;exact(YKd input ctxt s0 k c z rv q sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
split.
2:{ refine(conj(eq_trans _ Slot)(conj(eq_trans(Cells 152 ltac:(lia))Msg)(fun H=>Linked(Y6Z x c msg eq_refl(Links H))))).
unfold Yl;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Post|].
refine(YghS bs tx msg fence first c z ev _(conj(Cells 32 ltac:(lia))_)_ Tc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ X=>X)).
- intros q Top;apply High;lia.
- unfold Yl;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcM4.
Module QyG.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QU QgV Qcc QdG QeW QJ QN QG QmJ Qak QbQ4.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition Yi6k {F}(start b:state 64 F):= (forall bo arr pl rows n bs cell s t,reached QG.entry_call start Yju s ->evaluate(YgI,s)=(None,t) ->Yg25 QG.entry_call start s t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell) /\ (forall bo arr pl rows n bs cell s t rv,reached QG.entry_call start Yaf s ->evaluate(Yaf,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Ya b(strlit "pl")pl ->w2n cell+8<=w2n bs ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell).
End QyG.
Module QcM5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 QcL9 QCI Qbd4.
Import QcLm QbS6 QbS5 ReachKey Q0h Qab.
End QcM5.
Module Qla.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QgV QJ QN QG QmJ QT Qab QaF.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qzy QbEy QeY QgR Qpx QaH Qbq QaR Qa4 FrameIterationWork QcI Qaz Qap QbT QCW Qcp BBCopy Qam Qkr Qao.
Import ListNotations.
  Definition Yi6l(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=244 \/w2n op=250) ->forall bs pl rows n bo arr tx log builder msg fence first,YmQ bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->YeZ(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.
Lemma Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YeZ a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site Ix.
pose proof(proj1(proj1 Ix))as(hp&old&fresh&warm&_&_&Lim&Fit&Tx&Fence&Msg&First&Bs&Ts&_).
destruct(YQC input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
exact(conj Floor(conj(YfP input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))Ix)).
Qed.
End Qla.
Module Q2M.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU Q0w QDd Qav Qao QzK Qgo QQ QF6 Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac QY Qjy Qab Qaj QcL9 Qp6 QCI QbFd Qbd4.
Import Qad Qai Qan Qa9 QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QaK QKH QcLB.
Import QLK Qaa QsF.
Import QcLC QAR Qly QbS6 QzK QkX.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=Yhu op) |_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(Yhu op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Import QcLD Qqh QbD QaF QIU QbW Qar Qb0 Qhv Qb9 QbM.
Import QcLm Qpx QJo QcLn QbYr QbS5 QbS4 QbS3 QsF ReachKey Q0h.
Lemma YQw input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=244 \/op=250) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydw(Yh(YfX op)))e(Yot op)z ->Yse(Yot op)z P) ->reached QG.entry_call start(Yh(YfX op))e ->reached(Ydw(Yh(YfX op)))e site x ->lower<=clock x -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->QJ.entry_call x f args p ls rt ->YJU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgaT price_site price_leaf Y4l price_leaf_closed _ _(price_route op Op)e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(YgaY op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
destruct(Yg9y price_site outside_price(Yhu op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)_ _ e s _ false(cut_setup op Op)(proj1(price_scan op Op))M(proj1 J)(fun B=>False_ind _(Bool.diff_false_true B))Price eq_refl)as(z&Rz&Rs&_).
refine(Yi5U input ctxt s0 k lower op z s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig(Cb z Rz)Rs _ Tail Low Here En).
intros l ty Enter.
destruct(YgX YgC _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Yhu op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YPs s a _ _ _ l ty Call Enter)).
- destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhu op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3q]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgaY op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_&Ix&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with|-Yd7 ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yi1 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import QZ QaU.
Lemma Yi6m input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=244 \/op=250) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydw(Yh(YfX op)))e(Yot op)z ->Yse(Yot op)z P) ->reached QG.entry_call start(Yh(YfX op))e ->reached(Ydw(Yh(YfX op)))e site x ->lower<=clock x -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->QJ.entry_call x f args p ls rt ->Yi3h(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(Yi3m _ bs pl rows n bo arr tx log builder msg fence first(YQw input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma Yi6n input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->YfX op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydw(Yh f0))e(Yot op)z ->Yse(Yot op)z P) ->YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->forall x p ls rt r z,reached(Ydw(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL e ev rec z/\Yl z ev 112=Yl x ev 112.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJg f W Ne Nw)as Kind.
refine(Yi3j input ctxt s0 k lower a u e e ev rec YgC _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6m input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgX YgC _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma Yi6o input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->YfX op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydw(Yh f0))e(Yot op)z ->Yse(Yot op)z P) ->YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcR(Ydw(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl.
exact(proj1(Yi6n input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)).
Qed.
Theorem Yi6p(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->YfX op=f0 ->mapped e ->Yj e=Yj(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->YZ s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydw(Yh f0))e(Yot op)z ->Yse(Yot op)z P) ->forall site x args p ls rt,reached(Ydw(Yh f0))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgAK s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(Yg9y wcall wcx(Yhu op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9v _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5S op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5R op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Yg9v _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(Yhu op)site)eqn:Mk.
- apply Yg9s in Mk;subst site;destruct Here as(_& <-).
exists(ev+n2w 240)%w;exact(Y9l x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgRW op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgaT price_site price_leaf Y4l price_leaf_closed _ _(price_setup_route op Op)z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi5R op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz price_site YfZd price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(Yi5T op _ z mid x(Yhu op)ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word).
exists key;exact(Y9l x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr).
pose proof Px as(_&_& (Ex&_) &_).
exact(Yg9r _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr(Yo0 x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(Yg9q s ev rec Sx)).
Qed.
End Q2M.
Module QcM6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU QDd Qav Qao QzK Qgo QQ Qaq QJ QN QcLl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac QY Qjy Qab Qaj QcL9 Qak Qp6 QCI QbFd Qbd4.
Import Qad Qai QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK Qaa QsF.
Import QcLC QAR Qly QbS6 QzK QkX.
Definition priced_arg op(args:list(exp 64)):=match args with|[Var Local name]=>bool_decide(name=Yhu op) |_=>false end.
Lemma priced_arg_eq op args:priced_arg op args=true ->args=[Var Local(Yhu op)].
Proof.
unfold priced_arg;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
apply bool_decide_spec in H;subst;reflexivity.
Qed.
Import QcLD QaF QIU QbW Qar Qb0 Qhv QbM.
Import QcLm Qpx QJo QbS5 QsF ReachKey Q0h.
Lemma Yi6q input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->YfX op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in forall z,reached(Ydw(Yh f0))e(Yot op)z ->Yse(Yot op)z P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P z Rz site x args ls rt R Here Enter en Pen pc l sh v y Ex Body.
subst f0.
pose proof(reached_trans _ _ _ _ _ _ Rz R)as At.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
destruct(price_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhu op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3q]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(YgaY op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgX YgC _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YPs x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya8 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
exact(Yi5N input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (Yo0 en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen) (Yi1 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body).
Qed.
End QcM6.
Module Qrm.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QbSA QgK QgV QaJ Qai QJ QN QG QmJ Qb9 Qaq QT Qab Qn7 QbS7 QnG QRL Qqh QbD QaF QAR QbS2 Qah Qjy Qly QQ Qac Qrt.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QSx QaH Qbq QaR Qa4 FrameIterationWork QcI Qaz Qap QbT QCW Qcp BBCopy Qam Qkr QbW Qao.
Import ListNotations.
Import Qla Q2M QbSC Qcm.
Import QcM6.
Import QbE Qkg Qar QbW Qao.
  Definition Yi6r(start:state 64 HostMemory.HostMemory)lower(code:N->Prop) (success:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) ->YZ(dec_clock x) ->code(w2n op) -> ~(exists z,success a z(w2n op) /\u=set_locals(locals a)z) ->forall ev rec,YaB a ev rec ->Yae a ev ->YH ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.
Theorem Yi6s input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi6l start lower ->Yna start lower ->Yi6r start lower(fun v=>v=244 \/v=250) (Yg9i).
Proof.
intros D start U P B AWH.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YIZ bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YX5 x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMF(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yj e=Yj(YaY a(n2w(w2n op))) ->forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YfX op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yj e=Yj(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Yi6q input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6o input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(Yg9n input ctxt s0 k lower a u e e ev rec YgC(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6p a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
destruct(YgAH start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e f0 Kind Rl Re Fe=>WWcb e f0 Kind Rl Re Fe)Body)as[Ok|Bad];[exact Ok|exfalso;exact(NLz Bad)].
Qed.
Theorem Yi6t input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi6l start lower ->Yna start lower ->Yg9z start lower ->Yg9d start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch P2 Arena.
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun H=>False_ind _(NLop H))P2 Arena). }
destruct(classic(exists z,Yg9i a z(w2n op) /\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(fun _=>Lz)P2 Arena). }
apply(Yg5X start x y u pc Bx Run Ey P2).
exact(Yi6s input ctxt s0 k lower D U P B AWH head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena Lop NLz).
Qed.
End Qrm.
Module QP4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU Q0w QDd Qbe Qav Qao QzK Qgo Qbp QEa QQ Q3X Q8h Q8R Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac QY Qjy Qab Qaj QcL9 Qak Qp6 QCI QbFd Qbd4.
Import Qad Qai Qan Qa9 QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK Qaa QaJ.
Import QcLC QbS6 QzK QkX.
Import QcLD Qqh QbD QaF QIU QbW Qar Qb0 Qhv Qb9 QbM.
Import QcLm Qpx QJo QbS5 QsF ReachKey Q0h.
Import Qbd7 QuQ QyV Qfo Qbo QUF Qbd6.
Lemma Yi6u op(mid x:S)val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt: (op=241 \/op=242) ->mapped mid ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Ygh mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yd7 mid bs pl rows n bo arr tx log builder msg fence first ->YdFI mid ev val ->Ydcq mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid site x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->YJU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaT. }
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&u&E&R)];[discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ ext_closed _ _ _ _(proj1(M:mapped g))gate_no_ext R)as No.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- match goal with Run:evaluate(YVi,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YI _ _ _ _ Gate(M:mapped g))as Mu.
destruct(Ygaa _ _ _ _(proj1(proj2(Ygai op Op)))Mu R Mark)as(-> & ->).
destruct(Ydd2 g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl) (Yo0 mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (Yi1 mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (Ydcr mid g _ _ _ Pr eq_refl eq_refl eq_refl)(YXg mid g _ _ eq_refl Placed)Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
destruct(proj2(proj2(Ygai op Op)))as(rest&Eq);rewrite Eq in Here;destruct Here as(_& <-).
refine(Yi3n u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma Yi6v input ctxt s0 k lower op z(s x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped s ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in P s ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhu op)(ev+n2w 240)%w ->Yse(YeI op)z P ->reached(YeI op)z(Ygah op)s -> (forall ls rt,QJ.entry_call s(strlit "calculate_delegation_cost")[Var Local(Yhu op)]Yjt ls rt ->reached QG.entry_call start Yjt(set_locals ls(dec_clock s))) ->reached(Ygah op)s site x ->lower<=clock x ->YN site(strlit "ext_code_of")args ->QJ.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->YJU(set_locals ls0(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya5 _ _ _ _ R)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold Ygah,price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);pose proof(Yi1 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(Ygaa _ _ _ _(proj1(Ygab 244(or_introl eq_refl))) (Ms:mapped en)Tail Mark)as(-> & ->).
destruct Here as(_& <-).
exact(Yi3n en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(Yjt,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Yo0 x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
pose proof(Yay _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>change(clock x<=clock y)in Time;pose proof(YdFJ en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Placed;pose proof(YdFC en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr(Same s en eq_refl Live)Call Inner)as Py;destruct(Yi3l input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first D(Real _ _ Enter)U Saved ltac:(lia)Floor Ien Order Aen(proj1 Range)(proj2 Range)Call)as(Iy&Ky);lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi6u op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0 Op(YI _ _ _ _ Call Ms)Fr Floor Order(Same y mid eq_refl Py) (Yi1 y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl) (YXg y mid ev rv eq_refl Placed)(Ydcr y mid _ _ _ Ky eq_refl eq_refl eq_refl)_ Tail Here Ex)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YVq input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeI op)e site x ->lower<=clock x -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->QJ.entry_call x f args p ls rt ->YJU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
destruct Kind as[->| ->].
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgaT price_site price_leaf Y4l price_leaf_closed _ _(proj1(Ygai op Op))e x site(proj1 M)At Mark)as(s&Price&Tail).
destruct(Ygao op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live&Ix&_) &Orig).
refine(Yi6v input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt D U Saved Op(path_mapped _ _ _ _ M Price)Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(YgX Yb5 _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local(Yhu op)]Reach Price(conj eq_refl eq_refl))as(a&R&Call).
exact(reached_child _ _ _ _ _ _ R(YPs s a _ _ _ l ty Call Enter)).
- destruct(paid_shapes op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhu op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3q]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
destruct(Ygao op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J At Mark)as((_&Ix&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
exists(ev+n2w 240)%w.
refine(conj Floor(conj Order(conj _(conj eq_refl(or_introl _))))).
{ lazymatch goal with|-Yd7 ?en _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yi1 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)end. }
pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma Yi6w input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeI op)e site x ->lower<=clock x -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->QJ.entry_call x f args p ls rt ->Yi3h(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Kind Here En.
exact(Yi3m _ bs pl rows n bo arr tx log builder msg fence first(YVq input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fr Floor Order J Cb Reach At Low Kind Here En)).
Qed.
Lemma Yi6x input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->YdB Yia f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcR(before_mark Yb5(Yh f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJg f W Ne Nw)as Kind.
refine(Yi3k input ctxt s0 k lower a u e e ev rec Yb5 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6w input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QP4.
Module Qrh.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QbSA QgK QbSB QgV QaJ Qai QJ QN QG QmJ Qaq QT Qab QnG QRL Qqh QbD QaF Qah QQ Qac Qrt.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QSx QeY QgR QaH Qbq QaR Qa4 FrameIterationWork QcI Qaz Qap QbT QCW Qcp BBCopy Qam Qkr QbW Qao.
Import ListNotations.
Import Qla QbSC Qcm.
Import QbS8 BBCall Qbo QyV QUF QP4.
Definition Yi6y(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in YrZ(dec_clock x)y j ->~YbH(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yer(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yks(dec_clock x)u pc ->eval a Yaq=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->forall bs pl rows n bo arr tx log builder msg fence first,YmQ bs pl rows n bo arr tx log builder msg fence first(dec_clock x) ->YeZ(dec_clock x)bs pl rows n bo arr tx log builder msg fence first.
Lemma Yi6z start lower:Yi6y start lower ->Yi6l start lower.
Proof.
intros B head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Lop.
exact(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Lop))).
Qed.
Definition Yi70 {F}(start:state 64 F)lower:=forall s u e ev rec,reached QG.entry_call start Yz s ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yj e=Yj(YaY s(n2w 241)) ->YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,f=strlit "is_account_alive" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))e(rjbL e ev rec)site f args.
Theorem paid_call input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yi6y start lower ->Yna start lower ->bb_ww_callWS start lower ->bb_ww_callGS start lower ->Yi70 start lower ->YgA7 start lower ->YgA3 start lower.
Proof.
intros D start U P B AWH WS GS Alive Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 P2 Arena.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(N.eq_dec(w2n op)241)as[E241|N241].
2:{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun H=>False_ind _(N241 H))P2 Arena). }
destruct(classic(exists z,YgA4 a z/\u=set_locals(locals a)z))as[Lz|NLz].
{ exact(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42(fun _=>Lz)P2 Arena). }
apply(Yg5X start x y u pc Bx Run Ey P2).
intros ev rec Ex Pb Fr Gap.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Ycl head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YIZ bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YX5 x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_introl E241)bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMF(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(match YgAJ start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ Body with or_introl ok=>ok|or_intror bad=>False_ind _(NLz bad)end).
intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9n input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>WS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yg9o input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>GS a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap z p ls rt site args R Here En)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;exact(Alive a u e ev rec Site Body Low Rl Re Fe Ex Fr Gap site f args Al Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
assert(Op:241=241 \/241=242)by auto.
pose proof(YTc input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
exact(Yi6x input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
Qed.
End Qrh.
Module QcM7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qav QQ QbS5 Qaq QJ QN QCI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import Qac QU QIc ReachKey Q0h Qp6 Qaj Qab Qao Qaf.
Import QbFd Qbc QIL Qb9 Qak QaMh QcLn QuQ QJo QbA Qadj Qadk Qcs QbD QDd.
Example paid_warm_check op:(op=241 \/op=242) ->rrk_check wcall wcx(YfZe op)Yi5P(Yhu op)(YMA op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;reflexivity. Qed.
Theorem Yi71 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first site f args:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) -> (f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->YcR(YMA op)s(fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr Root Sep Kind u body ls rt r t At Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=Y91 \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y91,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YdE9 u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep(YdEJ en t body r B(proj1 Mu)Run)Dom End);[|exact Live].
intros addr Away;assert(Safe:Yft body en addr).
{ destruct B as[->| ->].
- apply(YdEI en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YCX(Yh guestFn_charge_gas)en ev(YdB[]) [64;184]addr(proj1 Mu)Ev(Yz5[]0 eq_refl) (Yxj[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(YhE body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
Qed.
Lemma Yi72 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in Yse(YMA op)s P ->forall site args,YN site(strlit "calculate_delegation_cost")args ->YdEz(YMA op)s P(Yhu op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in*.
assert(Pen:P en)by(exact(Yo0 x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs&_&L&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd L)as ->.
apply(YdFC en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.
Theorem Yi73 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in forall site f args,Yi5O f=true ->YN site f args ->YdE7(YMA op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold Yi5O in Check;apply orb_true_iff in Check as[Effect|Pure].
+apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;eapply(Yi71 op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence)x b ls rt(Some(panSem.Return rv))t At Px Enter Run Logic.I);intuition congruence.
+intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs&A&Look&_);pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb3 12 f Pure vs p ls rt Look(set_locals ls(dec_clock x))t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Yo0 x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
Theorem Yi74 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in(forall site args,YN site(strlit "calculate_delegation_cost")args ->YdEz(YMA op)s P(Yhu op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->P s ->Ya s(Yhu op)(ev+n2w 240)%w ->forall mark allow,forallb(YaF mark allow)(functions guestAst)=true ->rrk_check mark allow(YfZe op)Yi5P(Yhu op)(YMA op)=true ->forall site t,reached(YMA op)s site t ->mark site=true ->P t/\Ya t(Yhu op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Yo0 x y ev rec root bs pl rows n bo arr tx log builder msg fence first); [exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Yi73 op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,YfZe op q=true ->forall x y,reached(YMA op)s q x ->P x ->Ya x(Yhu op)(ev+n2w 240)%w ->evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold YfZe in L;apply orb_true_iff in L as[L|L].
- pose proof(YdD _(Yb3 5)q L x y None(YJ _ _(proj1 M)_ _ Rq)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yo0 x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
- assert(Orig:q=YdFO(Yhu op))by(destruct q;try discriminate;apply andb_true_iff in L as[_ Eq];now apply bool_decide_spec in Eq).
subst q.
exact(YdFP x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,Yi5P f=true ->YN site' f args ->YdEz(YMA op)s P(Yhu op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold Yi5P in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(Yg9p mark allow(YfZe op)Yi5P(Yhu op)(YMA op)s P(ev+n2w 240)%w Tr Leaves Calls Closed(YMA op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt&Kt).
exact(conj Pt Kt).
Qed.
End QcM7.
Module QcM8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU Q0w QDd Qbe Qao QzK Qbp QQ QF6 Q3X Q8h Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac QY Qab Qaj QcL9 Qak Qp6 QCI QbFd Qbd4.
Import Qai QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QaK QKH QcLB.
Import QLK.
Import QcLC QbS6 QzK.
Import QcLD QaF QIU QbW Qar Qb0 Qhv QbM.
Import QcLm Qpx QJo QbS5 QbS4 QbS3 QsF ReachKey Q0h.
Import Qbd7 QuQ Qfo Qbd6 QcM7.
Lemma Yi75 op(mid x:S)val ev: (op=241 \/op=242) ->mapped mid ->YdFI mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price(paid_tail op))mid delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Placed Dl At.
destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya5 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(Yi3T g x val ev M(YXg mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaT.
- match goal with Run:evaluate(YVi,g)=(None,u)|-_=>pose proof(YI _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Ygaa _ _ _ _(proj1(proj2(Ygai op Op)))Mu R eq_refl)as(Bad&_).
destruct Op as[->| ->];discriminate Bad.
Qed.
Lemma Yi76 op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in Yse main start P ->reached main start(price_and_warm name(paid_tail op))s ->P s ->reached(price_and_warm name(paid_tail op))s delegated_warm x ->exists key,Ya x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*.
- destruct(Ygaa _ _ _ _(proj1(Ygab 244(or_introl eq_refl))) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(Yjt,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Yo0 x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>pose proof(YdFJ en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;refine(Yi75 op mid x rv ev Op(YI _ _ _ _ Call Ms)(YXg z mid ev rv eq_refl Placed)_ Tail)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yi77(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->YZ s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybh s ev msg ->YbV s msg 152 ->YbV s msg 160 ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yse(YeI op)e P ->forall site x args p ls rt,reached(YeI op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x)).
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgAK s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgRe op Op)as(Cut&Only&Scan&_).
destruct(Yg9y wcall wcx(Yhu op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9v _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:Yse(YMA op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi72 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi74 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Yg9v _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr).
{ destruct(wmark(Yhu op)site)eqn:Mk.
- apply Yg9s in Mk;subst site;destruct Here as(_& <-).
exists(ev+n2w 240)%w;exact(Y9l x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgRg op e x site args Op M At Here Mk)as(-> & ->).
destruct(YgaT price_site price_leaf Y4l price_leaf_closed _ _(proj1(Ygai op Op))e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(Ygao op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(Yi76 op _ e mid x(Yhu op)ev rec ev bs pl rows n bo arr tx log builder msg fence first Op M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word).
exists key;exact(Y9l x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr).
pose proof Px as(_&_& (Ex&_) &_).
exact(Yg9r _ ev rec ev bs pl rows n bo arr tx log builder msg fence first addr(Yo0 x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Ex Addr(Yg9q s ev rec Sx)).
Qed.
Lemma Yi78 input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->forall site x args p ls rt,reached(YeI op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y60 rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb.
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
exact(Yi77 a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba(proj1 Ix)Links W1 W2 J Cb).
Qed.
End QcM8.
Module QcM9.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qb9 Qav QbS4 QKN QuQ Qaq Qak.
Import ListNotations.
Open Scope N_scope.
Definition Yi79(q:prog 64):=negb(sender_site q) &&match q with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_account") |_=>false end.
Definition Yi7A:=Eval vm_compute in grow_bad Yi79[]20.
Definition Yi7B f:=negb(YdB Yi7A f) ||bool_decide(f=strlit "ext_code_of") ||bool_decide(f=strlit "calculate_delegation_cost").
Definition Yi7C:=excludes_site Yi79 Yi7B.
Definition Yi7D(item:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst item=strlit "ext_code_of") ||YaF Yi79 Yi7B item.
Example getter_closed:forallb Yi7D(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example getter_roots op:(op=241 \/op=242) ->Yi7C(YeI op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma Yi7E fs f ps body sh:forallb Yi7D fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->Yi7B f=true ->f=strlit "ext_code_of" \/Yi7C body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold Yi7D,YaF in Closed;cbn[fst snd]in Closed;rewrite A in Closed.
apply orb_true_iff in Closed as[Yes|No];[left;now apply bool_decide_spec in Yes|right;exact No].
Qed.
Lemma Yi7F f ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->Yi7B f=true ->f=strlit "ext_code_of" \/Yi7C body=true.
Proof. exact(Yi7E(functions guestAst)f ps body sh getter_closed). Qed.
Local Opaque guestAst Yi Yi7A.
Lemma Yi7G {F} (s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->Yi7B f=true ->f=strlit "ext_code_of" \/Yi7C b=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yi7F f ps body sh D A).
Qed.
Section Origin.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition Yi7H(q:prog 64)(u:state 64 F):=exists site x args ls rt,reached root start site x/\YN site(strlit "ext_code_of")args/\ entry_call x(strlit "ext_code_of")args q ls rt/\u=set_locals ls(dec_clock x).
Lemma Yi7I p(s:state 64 F)q u:code s=Yi ->reached root start p s ->child_run p s q u ->Yi7C p=true ->Yi7C q=true \/Yi7H q u.
Proof.
intros C At Step;destruct Step;unfold Yi7C;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- assert(A:Yi7B f=true)by(destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto).
destruct(Yi7G _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q as[A _].
destruct(Yi7G _ _ _ _ _ _ C H A)as[->|Ok];[right;do 5 eexists;exact(conj At(conj(conj eq_refl eq_refl)(conj H eq_refl)))|left;exact Ok].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Lemma Yi7J(x:state 64 F)args q ls rt u b:code x=Yi ->entry_call x(strlit "ext_code_of")args q ls rt ->child_run q(set_locals ls(dec_clock x))b u ->Yi7C b=true.
Proof.
intros C(vs&_&L&_)E.
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fc L)as Eq;rewrite Eq in E.
assert(Sh:exists t,Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]t/\Yi7C t=true)by(eexists;split;[reflexivity|vm_compute;reflexivity]).
destruct Sh as(t&Sh&Safe).
rewrite Sh in E;inversion E;subst;try exact Safe.
match goal with En:entry_call _ _ _ _ _ _|-_=>destruct(Yi7G _ _ _ _ _ _(C:code(set_locals ls(dec_clock x))=Yi)En ltac:(vm_compute;reflexivity))as[Bad|Ok];[discriminate Bad|exact Ok]end.
Qed.
Theorem Yi7K q u:code start=Yi ->Yi7C root=true ->reached root start q u ->Yi79 q=true ->Yi7H q u.
Proof.
intros C Safe R Mark.
assert(J:Yi7C q=true \/Yi7H q u).
{ clear Mark;induction R;[now left|].
destruct IHR as[A|(site&x&args&ls&rt&At&Here&Enter& ->)].
- exact(Yi7I _ _ _ _(YJ _ _ C _ _ R)R H A).
- left;exact(Yi7J _ _ _ _ _ _ _(YJ _ _ C _ _ At)Enter H). }
destruct J as[J|J];[|exact J].
unfold Yi7C in J;destruct q;cbn[excludes_site]in J;rewrite Mark in J;discriminate J.
Qed.
End Origin.
End QcM9.
Module QcMA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT QU Qao QzK QEa QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac QY Qab Qaj QcL9 Qak Qp6 QCI Qbd4.
Import Qai QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QaK QKH QcLB.
Import QLK.
Import QcLC QbS6 QzK QkX.
Import QcLD QaF QIU QbW Qar Qb0 Qhv QbM.
Import QcLm Qpx QJo QbS5 QsF ReachKey Q0h.
Import QuQ QyV Qfo QUF QcM9 QP4 QKN QjI Q3H Qeh.
Lemma Yi7L(x:S)args p ls rt:mapped x ->Yi3h x ->YN(Yh guestFn_ext_code_of)(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->ga_rt(set_locals ls(dec_clock x)).
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&_&_&R&I&Addr&Target) (_& <-) (vs&Av&L&_).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr")]=Some vs)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key.
match goal with|-Yam ?en _ _ _ _ _ _ _ _ _ _ _ _/\ _=>exact(conj(YTo x en _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl) (conj(proj1(Ygr en bs tx key(Yd1 x en _ _ eq_refl I) (YB3 x en _ _ _ Target eq_refl eq_refl eq_refl)))eq_refl))end.
Qed.
Lemma Yi7M input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeI op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:Yi79 site=true).
{ unfold Yi79;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi7K _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
refine(Yi7L _ _ _ _ _(Mx:mapped(set_locals ls(dec_clock x)))_ Here0 Entry).
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6w input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _(or_introl eq_refl)Here Enter).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcMA.
Module QcMB.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QgV QJ QN QmJ QT Qab.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QaH Qbq QaR Qa4 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import BBCall.
End QcMB.
Module QY4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qav Qao QzK Qgo Q8r Qbp QbH QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qac QY Qab QcL9 Qak Qp6 QCI Qbd4.
Import Qsr Qai Qan Qa9 QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK QaJ.
Import QcLC QbS6 QzK QkX.
Import QcLD QbM.
Import QcLm Qpx QJo QbS5 QsF ReachKey Q0h.
Import QuQ QyV Qfo QUF Qbd6.
Import QcLo QKN QVy.
Definition Yi7N op:=match paid_tail op with DecCall _ _ _ _ t=>t|_=>panLang.Skip end.
Lemma Yi7O op:(op=241 \/op=242) ->paid_tail op=Ydd3(Yi7N op).
Proof. intros[->| ->];reflexivity. Qed.
Example alive_code_path:route_to Yi3o alive_call YXU(YeI 241)=Some(paid_tail 241) /\ YXU(strlit "ext_code_of")=true.
Proof. split;vm_compute;reflexivity. Qed.
Example sender_code_path op:(op=241 \/op=242) ->route_to Yi3o sender_site YgRq(YeI op)=Some(paid_tail op) /\ YgRq(strlit "ext_code_of")=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Lemma Yi7P input ctxt s0 k lower op(e x:S)ev rec bs pl rows n bo arr tx log builder msg fence first site mark allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (op=241 \/op=242) ->mapped e ->YH ev ->w2n YG<=w2n bs ->Yal bs tx ->Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->let P:=fun u=>Ygh u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI op)e P ->reached QG.entry_call start(Yh(Yax op))e ->reached(YeI op)e site x ->lower<=clock x ->forallb(YaF mark allow)(functions guestAst)=true ->route_to Yi3o mark allow(YeI op)=Some(paid_tail op) /\allow(strlit "ext_code_of")=true ->mark site=true ->mark(paid_tail op)=false ->exists z,reached(YeI op)e(Yi7N op)z/\reached(Yi7N op)z site x/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Closed(Route&Ok)Mark No.
destruct(YgaT Yi3o mark allow Closed _ _ Route e x site(proj1 M)At Mark)as(s&Price&Tail).
pose proof(path_mapped _ _ _ _ M Price)as Ms.
destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(q&u&Edge&Rest)];[congruence|].
pose proof(reached_child _ _ _ _ _ _ Price Edge)as Child.
rewrite(Yi7O op Op)in Edge;unfold Ydd3 in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeP _ _ Closed _ _ _ _ _ _(proj1 Ms)H Ok)as Safe;pose proof(YaU _ _ Closed _ _ _ _(proj1(path_mapped _ _ _ _ M Child))Safe Rest);congruence end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>rename H into Enter end.
pose proof Enter as(vs&_&L&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fc L)as ->.
assert(Here:YN(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(Yi7O op Op);split;reflexivity).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Reach Price Here)as(a&R&Call).
pose proof(Yay _ _ _ _ Rest)as Bound.
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Rest))as T1.
destruct(Yi5Z input ctxt s0 k lower op e s ev rec bs pl rows n bo arr tx log builder msg fence first _ _ _ _ _ D U Saved Op M Fr Floor Order J Cb Reach Price ltac:(lia)Here Enter)as(Ix&key&Addr&Target).
eexists;split;[exact Child|split;[exact Rest|]].
lazymatch goal with B:evaluate(_,set_locals ?ls(dec_clock s))=(Some(panSem.Return ?rv),?y)|-_=>change(clock x<=clock y)in Bound;pose proof(Yi3Z input ctxt s0 k _ y rv lower bs pl rows n bo arr tx log builder msg fence first key D(reached_child _ _ _ _ _ _ R(YPs s a _ _ _ ls _ Call Enter))U Saved ltac:(lia)Floor Ix Order Addr Target B)as Iy;apply(YfE y);[reflexivity|exact Iy]end.
Qed.
Fixpoint alive_path(q:prog 64):bool:=if alive_call q then match q with|DecCall _ _ f _ t=>YXU f&&excludes_site alive_call YXU t|_=>false end else match q with|Dec _ _ _ t=>alive_path t|Seq p t=>alive_path p&&excludes_site alive_call YXU t|If _ p t=>alive_path p&&alive_path t|panLang.Skip=>true|_=>false end.
Example paid_alive_path:alive_path(Yi7N 241)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi7Q {F} p:alive_path p=true ->forall(s x:state 64 F)site,code s=Yi ->reached p s site x ->alive_call site=true ->Yj x=Yj s.
Proof.
induction p;intros Scan st0 st1 site C At Mk;cbn[alive_path alive_call]in Scan;try discriminate Scan;try solve[match type of Scan with context[if ?b then _ else _]=>destruct b in Scan;discriminate Scan end];destruct(Ya5 _ _ _ _ At)as[(_& <-)|(q&u&Edge&Tail)];try reflexivity;pose proof(YfB _ _ _ _ C Edge)as Cu;inversion Edge;subst.
- exact(IHp Scan _ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk).
- apply andb_true_iff in Scan;pose proof(YaU _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
- apply andb_true_iff in Scan;match type of Tail with reached(if ?b then _ else _)_ _ _=>destruct b end; [exact(IHp1(proj1 Scan)_ _ _ Cu Tail Mk)|exact(IHp2(proj2 Scan)_ _ _ Cu Tail Mk)].
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeP _ _ alive_closed _ _ _ _ _ _ C E(proj1 Scan))as Safe;pose proof(YaU _ _ alive_closed _ _ _ _ Cu Safe Tail);congruence end.
- match type of Scan with context[if ?b then _ else _]=>destruct b eqn:Cond in Scan end;[|discriminate Scan].
apply andb_true_iff in Scan;pose proof(YaU _ _ alive_closed _ _ _ _ Cu(proj2 Scan)Tail);congruence.
Qed.
End QY4.
Module QcMC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qao QzK QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 QY Qaf Qab Qaj QcL9 Qp6 QCI Qbd4.
Import Qad Qsr Qai QG QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK Qaa.
Import QcLC QbS6 QzK QkX.
Import QcLD Qqh QbD QaF QIU QbW Qar Qb0 Qhv QbM.
Import QcLm Qpx QJo QbS5 ReachKey Q0h.
Import QuQ QyV Qfo Qbo QUF QP4.
Import QcLN QY4 QVy.
Lemma Yi7R input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->let P:=fun v=>Ygh v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yse(YeI 241)e P ->YN site(strlit "is_account_alive")args ->YcR(before_mark Yb5(Yh f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(Yi4H input ctxt s0 k lower a u e e ev rec Yb5 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Yk2 e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ynw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Ypu a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya8 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7P input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXU D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7Q _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYl 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
End QcMC.
Module QcMD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qao Qgo QQ Qaq QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qaf Qab QcL9 QCI Qbd4.
Import QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK.
Import QcLC QbS6.
Import QcLD QbM.
Import QcLm Qpx QJo QbS5 ReachKey Q0h.
Import Qbo QUF.
Import QcLo QKN.
Import QsY Qbc QIL QXn QY4 Qbe5 Qbtw Q4l Qws QaY.
Definition Yi7S op:=before_mark Yr2(Yi7N op).
Definition sender_tail op:=match route_to Yr2 sender_site YgRq(Yi7N op)with|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Definition Yi7T op:=Seq(discard "extend_memory"[Y4p])(sender_tail op).
Definition sender_leaf q:=Yni q||arithmetic_read_only(arithmetic_reader 12)q.
Definition Yi7U f:=arithmetic_reader 12 f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "is_account_alive").
Lemma Yi7V op:op=241 \/op=242 ->route_to Yr2 sender_site YgRq(Yi7N op)=Some(Yi7T op) /\ checked_sequence_spine Yr2 YhAX(Yi7N op)=true/\ checked_binding_spine sender_site YgRq(sender_tail op)=true/\ fallthrough_check sender_leaf Yi7U(Yi7S op)=true/\ fallthrough_check sender_leaf(fun _=>false)(before_mark sender_site(sender_tail op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Section Contexts.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>Yi5a x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma Yi7W main(s t:state 64 F)allow:YH ev ->mapped s ->P s ->fallthrough_check sender_leaf allow main=true -> (forall site f args,allow f=true ->YN site f args ->YdE7 main s P site f args) ->evaluate(main,s)=(None,t) ->P t.
Proof.
intros Fe M I Check Calls Run.
refine(YdE8 main s P(Yi5b ev bs pl rows n bo arr tx log builder msg fence first)sender_leaf allow _ Calls main Check s t(reached_root _ _)I Run).
intros q Pass x y R J E;unfold sender_leaf in Pass;apply orb_true_iff in Pass as[Store|Read].
- destruct q;try discriminate Store;exact(Yi5d ev bs pl rows n bo arr tx log builder msg fence first Fe x y _ _ Store J E).
- pose proof(YdD _(Yb3 12)q Read x y None(YJ _ _(proj1 M)_ _ R)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);destruct J as(V&Ix).
split;[rewrite(f_equal snd Data:globals y=globals x);exact V|].
exact(Yi1 x y _ _ _ _ _ _ _ _ _ _ _ _ Ix Data D B).
Qed.
End Contexts.
End QcMD.
Module QcME.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd3 QSu Qas QT Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbd5 Qab QcL9 QCI Qbd4.
Import QbM.
Import SourceSemantics Parameters.
Import extra.
Import QKH QcLB.
Import QLK.
Import QcLC QbS6.
Import QcLD QbM.
Import QcLm Qpx QJo QbS5 ReachKey Q0h.
Import QuQ QUF.
Import QcLo.
Import QIL QXn QY4 Qbtw Q4l.
Import QcMD Qck Qag.
Example paid_keeps_active op:(op=241 \/op=242) ->keeps_key(strlit "ev")Ynj(YeI op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End QcME.
