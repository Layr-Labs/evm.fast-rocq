From Candidate Require Import ProofBatch0088 ProofBatch0084 ProofBatch0089 ProofBatch0059 ProofBatch0010 ProofBatch0035 ProofBatch0021 ProofBatch0036 ProofBatch0063 ProofBatch0006 ProofBatch0007 ProofBatch0054 ProofBatch0025 ProofBatch0057 ProofBatch0000 ProofBatch0011 ProofBatch0024 ProofBatch0013 ProofBatch0043 ProofBatch0062 ProofBatch0073 ProofBatch0078 ProofBatch0058 ProofBatch0081 ProofBatch0003 ProofBatch0004 ProofBatch0055 ProofBatch0047 ProofBatch0108 ProofBatch0129 ProofBatch0092 ProofBatch0002 ProofBatch0001 ProofBatch0026 ProofBatch0034 ProofBatch0128 ProofBatch0124 ProofBatch0045 ProofBatch0014 ProofBatch0032 ProofBatch0067 ProofBatch0023 ProofBatch0022 ProofBatch0019 ProofBatch0039 ProofBatch0066 ProofBatch0018 ProofBatch0044 ProofBatch0082 ProofBatch0090 ProofBatch0123 ProofBatch0099 ProofBatch0080 ProofBatch0095 ProofBatch0029 ProofBatch0076 ProofBatch0125 ProofBatch0120 ProofBatch0097 ProofBatch0100 ProofBatch0077 ProofBatch0121 ProofBatch0012 ProofBatch0037 ProofBatch0056 ProofBatch0107 ProofBatch0091 ProofBatch0098 ProofBatch0096 ProofBatch0046 ProofBatch0103 ProofBatch0085 ProofBatch0040 ProofBatch0074 ProofBatch0086 ProofBatch0101 ProofBatch0051 ProofBatch0069 ProofBatch0083 ProofBatch0052 ProofBatch0071 ProofBatch0114 ProofBatch0072 ProofBatch0005 ProofBatch0075 ProofBatch0118 ProofBatch0126 ProofBatch0064 ProofBatch0065 ProofBatch0104 ProofBatch0127 ProofBatch0068 ProofBatch0070 ProofBatch0102 ProofBatch0053 ProofBatch0116 ProofBatch0020 ProofBatch0079 ProofBatch0111 ProofBatch0049 ProofBatch0119 ProofBatch0122 ProofBatch0087 ProofBatch0094 ProofBatch0093 ProofBatch0060 ProofBatch0109 ProofBatch0009 ProofBatch0042 ProofBatch0028 ProofBatch0038 ProofBatch0041.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith List.
From Galette.cakeml.semantics.ffi Require ffi.
Module QcZc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QP2 SiteTracker QF4 Qe0 QtL QjO QAJ Qap QaG QQ QN QT QJ QU.
Open Scope N_scope.
Import QUo Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import SourceSemantics.
Import HostMemory.
Import QhD QfB Qap QaG QQ QJ QN Qcs QRk Qab.
Import ListNotations.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QcZb Q5F QcQk Q9b QjI QbF Qbb Qug.
Lemma Yiff(en z:T)r child rec parent prev cut:mapped en ->YF en child ->YH child ->YH parent ->w2n rec<=w2n child ->w2n child+280<=w2n prev ->evaluate(Qcs.finish_body,en)=(r,z) ->cut<=clock z ->YcG en parent prev -> (forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->evaluate(YcH,sn)=(None,mid) ->cut<=clock mid ->exists bs tx msg fence first,YiYZ en mid child rec parent prev[]bs tx msg fence first) ->YifX en parent prev.
Proof.
intros M A Fc Fp Bound Gap Run Low Full Effect ds Site.
destruct(YifV en ds Site)as(sn&mid&Path&Eq&Ch&Body&Key&Mem&_).
assert(After:YcG mid parent prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(YdDa sn mid Other Body);change(YcG(Yj sn)parent prev);now rewrite Eq. }
pose proof(Ya7 _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Run Body)as Time.
destruct(Effect sn mid Path Eq Kind(eq_trans Ch A)Body ltac:(lia))as(bs&tx&msg&fence&first&Keep&Keys&Regions&Park).
destruct(YiJY en sn mid M Eq Body)as(D&Mono).
assert(Packets:forall p q,List.In(p,q)[(parent,prev)] ->YH p/\w2n child+280<=w2n q/\YcG en p q).
{ intros p q[Hit|[]];injection Hit as<- <-;auto. }
destruct(YiJU en mid child parent prev[]bs tx msg fence first Packets(YiJT en mid child rec Fc Bound Keep Keys)D Mono Regions Park)as((_& (_&_&K&_) &_) &_).
exact(YoF en mid parent prev Full D Mono K). }
refine(YoF mid ds parent prev After _ _ _).
- rewrite(YbH _ _ _ _(Y8 _ _ _ _ Site)).
exact(eq_sym(proj1(YiJY en sn mid M Eq Body))).
- intros low(hp&H&B);exists hp;exact(conj(eq_trans Key H)B).
- intros;now rewrite Mem.
Qed.
End QcZc.
Module QcZd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.
Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import QaG QJ QT Qap Qaa QQ SiteTracker.
Import QY QaV QZ Qac Qab QG Qad Qbv QtL QaH.
Import FrameIterationWork Qa3 Qb7 QaP.
Import Qcs Qjc Qah QaX Qkz Qa2 QKP QhD QRk Qbp QfH Qbu Qgf Qiu Qgx Qcj QBa QdH QcE Qit Qia.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import Qua QaQ Qaa Qa3 QaP Qcs QY QcZb Qd2 QbJ.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition Y7e(x:T):=forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->holds(suspended_output parent rec)(memory x) /\w2n(load_table(memory x)rec 48)<=w2n prev.
Definition Yifg(start:T)lower:=forall head x,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->Yb4 start x ->Y7e x/\ (forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->YifX en parent prev).
Theorem Yifh input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->Yifg start(cut+1) ->YwX start cut.
Proof.
intros D start Layout Heads head x y j H Pre On Run Ony Step Low Bx.
set(lower:=cut+1)in*.
pose proof Bx as Bank.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Ym1 y)by(destruct(Yfo y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg8Z(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&_).
assert(Ven:reached QG.entry_call start Qcs.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(Y2A input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YF in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YZc start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yl x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)by(apply Hi;rewrite Yq by exact Bd;change(w2n Yy)with scratchStart;lia).
unfold Yl in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yl in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg7e x child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&_).
destruct(Heads head x H Pre On Late Bank)as(Chain&Merge).
assert(C:YaC x child rec((parent,prev)::rest))by exact(conj Ev(conj Cr Ch)).
destruct(Chain child rec parent prev rest C)as(Out&Mark).
split;[|split].
- intros p r R A;rewrite Cr in R;injection R as<-;rewrite Mr in A;now injection A as<-.
- intros r p R A;rewrite Cr in R;injection R as<-;rewrite R8 in A;now injection A as<-.
- intros c0 r0 p0 b0 A B E F mid0 ep0 en0 r z I0 F0 S0 Ep0 Route0 Edge0 Ven0 Before0 Run0 Flow0 L0.
rewrite Ev in A;injection A as<-;rewrite Cr in B;injection B as<-.
rewrite Mr in E;injection E as<-;rewrite R8 in F;injection F as<-.
destruct(Y2A input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
refine(YifY input ctxt s0 k en0 child rec parent prev D Ven0 _ _ _ Fp ltac:(lia)Sc Gp(Merge child rec parent prev rest C ep0 en0 r z Route0 Edge0 Run0 Flow0 L0)).
+unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
+rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr.
+unfold Yl;rewrite Hi0;[exact G0|].
rewrite Yq by(pose proof(w2n_lt rec);lia);change(w2n Yy)with scratchStart;lia.
Qed.
End QcZd.
Module QcZe.
Import QfL Qap.
Import QcZT QcZU QcX1 Q9o QcSh QfI QfJ QcKc QiV Qlj Qa3 QaP QgQ QfD SiteTracker QU QaQ Qas.
Import Qbp QhK QXj Qup QcX4 Qbh4 Qdz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qdv Qcs QaG Qcj QQ QaH Qac Qb4 QJ Qab QcX8 Q60 QhO QcG QN Qaz Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcZc QcZd QcZb QbJ Qa2 QcSh.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem Yifi start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)) ->forall x a ep en z result child rec parent prev rest,Qbp.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->live_history L head x ->L x ->Yj a=Yj x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x ->Yim bs pl rows n bo arr tx log buf msg fence first x ->Y7e x ->YaC x child rec((parent,prev)::rest) ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->reached driver head Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(result,z) ->lower<=clock z ->YifX en parent prev.
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev rest Past On Tick Hist Lx Same Active Storage Saved Current Epi Test Entry Site Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof Active as((Bank&Keys) &Packet&_&Journal).
pose proof(path_mapped _ _ _ _ M(Yck head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yj a));now rewrite Same).
destruct(YiNs a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Geo(Ycc x a Same(proj2(proj1 Lx))) (Yf0 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same(Storage child rec _ Current))Epi)as(EpLinks&Protected&_).
pose proof(Ycc ep en Entry EpLinks)as Links.
pose proof(YpL x a en(Ynq x a Same) (YpL a ep en Protected(Ynq ep en Entry)))as High.
destruct(Y0N start x ep en Bank Test Entry High)as(kid&slot&par&prev0&kind&pm&tail&Parent).
pose proof Parent as(Chain&_&_&Fc&Low&Gap&Ahead&Fr&RoomP&Act&Cur&Link).
pose proof Current as(A&B&Spill);pose proof Chain as(C&D&Spill0).
rewrite C in A;injection A as<-;rewrite D in B;injection B as<-.
pose proof(YmQ x kid slot _ Spill0 _ Spill)as Equal;injection Equal as -> -> ->.
pose proof(proj1(Saved kid slot parent prev rest Current))as Output.
destruct(YiYU start x a ep en kid slot parent prev rest kind pm bs pl rows n bo arr tx log buf msg fence first floor Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage kid slot _ Chain)Same Epi Entry Output)as(Park&Ready).
refine(Yiff en z result kid slot parent prev lower Me Act Fc Fr ltac:(lia)Ahead Run Time _ _).
{ destruct Ready as(_&ev&r&p&pr&k&m& (Ev&R&_) & (P0&P8&_) &_&_&_&_&_&_&_&_&Full&_).
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-;rewrite Cur in R;injection R as<-.
rewrite(proj1 Link)in P0;injection P0 as<-;rewrite(proj1(proj2 Link))in P8;injection P8 as<-;exact Full. }
intros sn mid Path Eq Kind Ch0 Pre Cut.
destruct(Yiel en sn slot kid parent prev kind pm Path Cur Act Link)as(Ch&Tag&Msg).
unfold Ya in Tag,Kind;rewrite Tag in Kind;injection Kind as ->.
pose proof(Yi12 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank(Yi14 bs tx msg fence first x Keys)Epi Test Entry Protected)as Frames.
assert(Effect:YiYd en bs tx msg fence first kid slot parent prev pm lower).
{ refine(YiYs start x en bs pl rows n bo arr tx log buf msg fence first floor kid slot parent prev pm rest lower Me Bank High Parent Links Geo Ready Park Frames _).
intros s t _ _ _ _ _ _ _ Ret.
exact(Yiej bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head lower M Owned Room Bound Geo Setter x a ep en z result kid slot parent prev pm rest Past Lx Active Same Epi Entry Me High Site Parent Run Time t Ret). }
destruct(Effect sn mid(Y8 _ _ _ _ Path)Eq Tag Ch Msg Pre Cut)as((Words&Kept&Move&Parked) &Reads&_).
exists bs,tx,msg,fence,first;exact(conj Words(conj Kept(conj Move Parked))).
Qed.
End Driver.
End QcZe.
Module QcZf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork Qao Qay QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap QbS FrameIterationWork QaC.
Import Parameters.
Import QbG Qbp QaX Qcs QfH Qdz QcO QbS QfD.
Theorem Yifj {F}(iter site:state 64 F):code iter=Yi ->follows_route YwE YR iter YmH site ->exists mid ep,evaluate(Yex,YaZ iter)=(None,mid) /\Yj mid=Yj iter/\evaluate(Qdz.epilogue_call,mid)=(None,ep) /\eval ep Yl5=Some(ValWord(n2w 0)) /\Yj site=Yj ep.
Proof.
intros Code(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&q6&s6& [= <-] &E6&q7&last& [= <-] &E7&_& ->).
assert(S1:s1=YaZ iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad&_)|(_&Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad&_)|(_&Epi)];[discriminate Bad|].
assert(S6:s6=ep)by(inversion E6;reflexivity);subst s6.
assert(NotZero:~Ya mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w),Eq:(if _ then _ else _)=_|- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as<-;discriminate Eq end. }
destruct(Yaz YA Yex(YaZ iter))as(j&W).
destruct(Yaht _ _ j Step W)as[(_&Same&_)|(pc&u&n&_&Call&N&Last&_)].
- exists mid,ep;split;[exact Step|split;[exact Same|split;[exact Epi|split;[|inversion E7;reflexivity]]]].
inversion E6;subst.
match goal with G:eval _ _=Some(ValWord ?w),B:(if _ then _ else _)=_|- _=>destruct(negb(bool_decide(w=n2w 0)))eqn:Br in B;[discriminate B|];apply Bool.negb_false_iff in Br;apply bool_decide_spec in Br;subst w;exact G end.
- exfalso;apply NotZero;rewrite Last.
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yahy(Ybp(YaZ iter)pc)u n Code Call N);unfold Ybp,YaZ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcX,Ya;cbn[set_var set_locals locals res_var];repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QcZf.
Module QcZg.
Import QaU Qbtv QmV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qbe9 Qbdv Q18 QHO QbgS Qdl Qbe8 Qbdr Qbe6 QZ QT QcS Qa4 Qb1 Qil Qco Qc8 Qaa QbQ Qap QiK Qbk QaG QaQ Quk QQ Qbu Qj1 Qg5 Qxf Qqk Qac QJ Qab Qaj QjY Qlr QN Qa2 Qwz Qlk Qae Qby Qar QbgU Qxd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qkj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QmR QT QcS Qav QiZ Qlc QnH QQ Qeh QJ QN Qqa QG.
Open Scope N_scope.
Import Qai Qar Qct QaG QbP QbQ Qap Qaa Qab Qk0 Qb4 QaH QY QZ QSx QmD QQi Qco.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap:excludes_site YFp neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\YrL(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yifk input ctxt s0 k lower head last child rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)head ->mapped head ->Ya9 head child rec ->YH child ->w2n rec+104<=w2n child ->scratchStart<=w2n rec ->Yl head child 112=panSem.Word msg ->Yz1 head child rec msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->Ya9 last child rec.
Proof.
intros D start Init Root M(Ev&Cur&Em&Placed)Fr Gap Lo Ptr Mode U P Time Run.
destruct(YhA1 input ctxt s0 k lower head last child rec ret msg D Init Root Em Ev Cur Fr Gap Lo Ptr Mode U P Time Run)as(A&C&_&Keep).
refine(conj A(conj C(conj(Yuv _ head last _ _ Em Run)_))).
apply(YfA2 head last child Placed).
+intros a Field.
destruct(YeuK child rec a Fr Gap Field)as(Away&High).
refine(Keep a ltac:(lia) (or_intror High)_ Away).
destruct Field as(i&Off&Eq);left;right;exists i;split;[|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+destruct Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&Hi).
destruct child_start_cap as(Ex&Live&CapSafe).
assert(CapInit:YeK(w2n child)(globals head))by(exists fp,top;auto).
destruct(Y2Q _ head last _ _(proj1 M)Ex Live CapSafe CapInit Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)Y1x=Some(ValWord f))in Fptr.
rewrite(Yb6h(Yh guestFn_frame_start)head last _(proj1 M)eq_refl Run)in Fptr.
unfold Y1x in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
exists fp,sp;intuition lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yifl input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Ybn s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Ybn,s))) ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yqc s ev rec ->YgcU false s t ev rec ->YBm s ->Ycs t.
Proof.
intros D start Init Root U Pairs Time Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygd4 Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbD hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbD;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YH7 en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yrz en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7E en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygd5 Ybn s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5o en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVJ en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40)(Ybx en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXu en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(Ygd6 en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Yz1 entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Ygip s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbU _ _(YbM _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfS1 en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YuF opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbVf en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(At:reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)entry)by exact(reached_trans _ _ _ _ _ _ Root LocalStart).
assert(Ready:Ya9 entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D At(or_introl eq_refl)).
- apply(YfA2 opened entry child Placed).
+intros a(i&I& ->);apply Above.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+destruct Placed as(base&height&cap&f&top&_&_&_&_&_&_&_&T&Fp0&Bot&Fits&Max).
rewrite Gentry;exists f,top;auto. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ LocalStart))as CutTime.
rewrite Body in CutTime;cbn[snd]in CutTime.
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(YiU final t child cr Final(Yifk input ctxt s0 k lower entry final child cr out msg D Init At Men Ready Fr Gap Bottom Ptr Q U Pairs CutTime Body)).
Qed.
End QcZg.
Module QcZh.
Import QU QmV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qdl QT Qil Qco Qaa QbQ Qap QiK QaG QaQ QQ Qbu Qqk QJ Qab QjY Qlr QN Qa2 Qwz Qby Qar Qxd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qkj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QmR QT Qav QiZ Qlc QnH QQ Qeh QJ QN Qqa.
Open Scope N_scope.
Import Qar Qct QaG QbQ Qap Qaa Qab QaH QSx QmD QQi Qco.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap:excludes_site YFp neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\YrL(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qco QSx Qqk Qnk Qct QcZg.
Lemma Yifm {F}(op opened entry:state 64 F)ev rec m child cr:mapped op ->YZ op ->empty_word op ->YF op ev ->FLOOKUP(globals op)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->Ya op(strlit "msg")m ->Ya op(strlit "kind")(n2w 2) ->evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) -> (forall a,~YIJ cr a ->memory entry a=memory opened a) ->YH child ->empty_word entry ->Ya9 entry child cr.
Proof.
intros M Arena Em Ev Prev Top Room Msg Kind Run G Act Cur Other Fr Empty.
pose proof Arena as(hp&fp&top& (_&Fe&Se) &_&_&_&Low&_).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord top))in Se.
rewrite Top in Se;injection Se as<-.
pose proof(YH7 op opened ev m fp m _ _ M Ev Msg Fe Top Low(or_intror(N.le_refl _))Room(Ybx op m 120)Run)as CodeRoom.
pose proof(YIz op opened _ M Arena Run Logic.I)as Post.
destruct(YV4 op opened ev(n2w 2)m fp m _ _ M Em Ev(ex_intro _ rec Prev)Kind Msg Fe Top Low(or_intror(N.le_refl _))Room(Ybx op m 120)CodeRoom Run Post)as(cc&cr0& [= <-] &_&Cur0&Bottom&Gap&Placed&_).
pose proof Cur as C;rewrite G,Cur0 in C;injection C as<-.
refine(conj Act(conj Cur(conj Empty _))).
apply(YfA2 opened entry child Placed).
- intros a Field;apply Other.
destruct(YeuK child cr0 a Fr Gap Field)as(_&Bound).
intros(i&L&Eq);subst a.
pose proof(w2n_lt child);rewrite Yq in Bound by lia;lia.
- destruct Placed as(base&height&cap&f&top&_&_&_&_&_&_&_&T&Fp0&Bot&Fits&Max).
rewrite G;exists f,top;auto.
Qed.
End QcZh.
Module ReceiptHistoryRelocationStep.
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
Import QEu Qwr Qx7 Qab Qaj QaR Qau Qby QbYY QaE Qaz.
Open Scope N_scope.
  Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:=forall owns,Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns/\ forall b len,owns b len ->(w2n log+YP<=w2n b/\w2n(YE bs)+64<=w2n b) ->forall p,YD b len p ->memory y p=memory x p.
Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(YR3 x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.
Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yj y=Yj x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.
Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx&X);destruct(B owns Rx)as(Ry&Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.
Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:=covered_step s t tx msg/\history_relocation_step log s t bs tx msg fence first.
Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(YOE s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.
Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C&R)(E&S);exact(conj(YHC s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End ReceiptHistoryRelocationStep.
Module QcZi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaD Qio Qbf QbYY QbYa QqS QZ QT QbMi QbMl Qb0t QU Qav Qeu QajN QQ Qba Qeh Qf2 Qac QdF QEa Qaf Qaq Qaci QJ QbMj Qec Qaj QcF QaJ QWB QN Qau Qat Qaz Qbz QaT Qy6 Qae Qa9 QdB Qak Qkg Qa0 QFq QcU QbZ QkM QbIN QYW Qhl.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yu9:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qeh.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaD clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu9,One)) /\ YeU(strlit "htab_set")=true/\YeU(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Lemma marked_links {F}(s:state 64 F)tx: (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->YgC s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.
Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->reached clear_storage en site caller ->YJ site f args ->storage_clear_summarized_call f=true ->covered_step en caller tx msg/\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg/\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cov&Rel);split.
- exact(YHC en s t tx msg Cov(YOE s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel(history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(YOE en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\Yb0 s bs tx/\Yb7 s tx/\ (forall spec,List.In spec tx_rows ->Ygp s tx spec) /\ (forall off,off+8<=72 ->Yl s tx off=Yl en tx off) /\ (forall a,scratchStart<=w2n a ->memory s a=memory en a) /\ (forall a,YD msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YxO s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yl t tx off=Yl s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yic s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YBQ s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdbD clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdJ _(@Yb3 F 10)p Good s t r(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb3 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YSZ en s p(strlit "htab_set")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Operand:Ya z(strlit "key")(YE bs)).
{ exact(YftK en s p xs(YE bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yl z tx 24=Word(Yo row) ->Ybl z hp row ->YaT z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yl z tx 24=Word(Yo current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Yba z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yn z hp ->Yl z tx 24=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->YaT z hp row/\ YMH(Yo row)(array_order(table_arrays_at row)) (Yde(table_arrays_at row))key hp(Yaw row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YE bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first storage_mark_row(Yo row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yn in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Yba z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(Ydb1 z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y2V en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YHC en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf4I z t bs pl rows n bo arr tx log builder msg fence first O transaction_fields storage_mark_row row hp key(n2w 1)ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0(or_intror I)W). }
exact(YgQ6 z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run(marked_links z tx Links)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu9 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YSZ en s p(strlit "sk_make")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yu9(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YftC z t bs pl rows n bo arr tx log builder msg fence first ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(YjU z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YHC en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 z bs tx msg fence first base X Tables RX)as Group.
pose proof(Yff7 z t bs tx msg fence first O Group(or_introl Buffer) (proj1 Order)(proj2 Order)Names Domain Byte Words)as Post.
split;[exact(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I(_&Bound)p0 W;apply Words;right;pose proof(proj2 Order);unfold YD in W;lia. }
apply(Y7i z t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte(marked_links z tx Links)).
exact(YgQA z t bs pl rows n bo arr tx log builder msg fence first hp(YE bs)64 Tables Next Ptr Buffer(proj2 Order)Domain Byte Writes).
Qed.
End QcZi.
Module Q35.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaD QbZ QZ QT QJX QU Qwr QaE QiN QQ Qhl QP9 QYW Qac QbO QJ Qec QcF QkM Qb3h QlH Q2l QaJ QOB QWB Qau Qat QaT Qae QdB Qkg Qa0 QcU Qad.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.
Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp log ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X R RX)as Tables.
assert(J:O log YP).
{ left;unfold base;left;left;unfold YbE;right;right;right;left;right;split;reflexivity. }
split.
- apply(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(YZm s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I(L&_)p W.
destruct RX as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Ydo s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_&_&End);unfold YD in W;apply Write;lia.
Qed.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb0 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached commit en jset s -> (forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->Yaw row=20 ->w2n tx+72<=w2n(Yo row) ->YO7 z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzr en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEM jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb0 z bs tx).
{ apply(YftP s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbE;right;right;right;left;right;split;reflexivity. }
destruct(YV2 s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yaw row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yo row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaT z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yo current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Yba z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+destruct(Yf4I z last bs pl rows n bo arr tx log builder msg fence first O transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yen last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
+destruct(Yf4H false z last bs pl rows n bo arr tx log builder msg fence first O transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yen last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End Q35.
Module QcZj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QbZ QZ QT QUm QaE QiN QQ Qhl QP9 Qac QbO QJ Qec QcF QkM Qb8s Qb0k QaJ QWB Qat QaT Qae QdB Qkg Qa0 QcU.
Import ReceiptHistoryRelocationStep Q35.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem history_relocation_jdel {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb0 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YZP en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(YebS clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:Yy8 s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbE;right;right;right;left;right;split;reflexivity. }
destruct(YV2 s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yl z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaT z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 32=Word(Yo current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Yba z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame) (history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 z bs tx msg fence first base X Tables RX)as Group.
destruct(Yf0q z last bs pl rows n bo arr tx log builder msg fence first transaction_fields storage_outer_row(Yo row)value O(fun b len I=>or_introl I)Group Member Slot M T Eval)as(Post&Saved&_).
+intros _ h r H Bind ReadyR.
destruct Bind as((_&Cell) &_&_).
change(Yl z tx 32=Word(Yo r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(Yba z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+split;[exact(Yen last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p(or_intror I)W).
Qed.
End QcZj.
Module ReceiptHistoryCoveredDestroy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbYb QbZf QbYY QZ QT QbMl QaE QQ Qba QEa Qec Qab Qaj QaJ Qaz QbMq Qbz QaT QdB Qkg Qa0 QFq QDl QD8 QbZg Q1f QbZh.
Import ReceiptHistoryRelocationStep QcZi QcZj.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Theorem history_covered_destroy_storage {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(YftY en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
- destruct(YSZ en caller(YJx)(strlit "jdel")Y6F bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yl z tx 32=Yl en tx 32).
{ change(Yl(Yj z)tx 32=Yl en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym2 en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(history_transfer_trans log en caller t bs tx msg fence first _(history_transfer_trans log caller z t bs tx msg fence first _(history_transfer_trans log z last t bs tx msg fence first _(history_transfer_data log last t bs tx msg fence first(f_equal(@Yx F)Exit) (f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit))))).
+exact(history_clear_prefix_effects en caller YJx(strlit "jdel")Y6F bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(history_transfer_data log caller z bs tx msg fence first(f_equal(@Yx F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
+exact(conj(YgTG en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval) (history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End ReceiptHistoryCoveredDestroy.
Module QcZk.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZi QbZj QZ QT QbMm QU QaE QQ Qba Qac QEa QJ Qec Qab Qaj Qfc QbMs QbMr QaJ QOB QN Qat Qaz Qbz QaT Qae QdB Qkg Qa0 QFq QbZg Q1f.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q35.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem history_covered_modify_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->Yaw row=20 ->w2n tx+72<=w2n(Yo row) ->YO7 z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YftQ en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(YgTN en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval) (history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0H en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End QcZk.
Module ReceiptHistoryCoveredTransfer.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbZk QbYY QbZZ QT QJs QDz QU QaE QQ Qba Qac QJ Qec QaJ Qc5 Qaz Qbz QdB Qkg Qa0 QFq QbMu QDl QD8 QbZg Q1f QbZh.
Import ReceiptHistoryRelocationStep QcZk.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Import Parameters.
Theorem history_covered_account_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")address ->Ynu tx address ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(history_covered_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yzb en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End ReceiptHistoryCoveredTransfer.
Module QcZl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaD QbYb QbYY QfZ QbYa Q1f QbZ QZn QZ QT QJX QJs QU QQ4 QaE QQ Qhl QP9 Qac QbO QJ Qec Qaj QcF QkM QlH Q2l QaJ QWB Qat QsA QaT Qae QdB Qkg Qa0 QcU.
Import ReceiptHistoryRelocationStep Q35.
Open Scope N_scope.
Import panProps.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Theorem history_created_transfer_jset {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb0 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->Yci s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzr en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEM jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb0 z bs tx).
{ apply(YftP s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbE;right;right;right;left;right;split;reflexivity. }
destruct(YV2 s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yzb en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Ycb s z bs tx msg fence first).
{ intros X RX;refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgUf z bs tx msg fence first ca account_row stop row(Yca s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaT z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yo current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Yba z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(YeXU z last bs pl rows n bo arr tx log builder msg fence first transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi Query MapZ Tab Key Value Eval)as TablesLast.
destruct(YqA z last stop rv MapZ Stop Align Hi Eval)as(_&top&Pt&_&Le).
refine(YHC s z t tx msg _(YHC z last t tx msg _(YOE last t tx msg(f_equal(@Yx F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
+refine(Y7i s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgQA s z bs pl rows n bo arr tx log builder msg fence first hp log YP Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y7i z last tx msg stop top Stop Pt(proj1 Le)D B(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgQB z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
}
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf1P z(Yo row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf1S z last bs tx msg fence first account_row(Yo row)ca value rv O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(Yen last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QcZl.
Module QcZm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZi QbZl QfZ QbiQ Qbfe Qbfd QbZZ QT QDz QU QaE QQ Qba Qac QEa QJ Qec Qab Qaj Qfc QbMs QbMr QaJ QN Qc5 Qaz Qbz QaT QdB Qkg Qa0 QFq QbMu.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QcZl.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem history_created_modify_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")ca ->Yci en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Yca en u bs tx msg fence first ca(fun X V=>proj1(proj2 Cov X V))CK)as Held.
destruct(Yggs en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_created_transfer_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0H en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Import Parameters.
Theorem history_readable_transfer_commit {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ynu tx sender \/Yci z bs tx msg fence first sender) -> (Ynu tx recipient \/Yci z bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\history_transfer_step log z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym2 en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ynu tx key \/Yci z bs tx msg fence first key)).
{ destruct(YId en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgT2 z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(history_covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact Step.
- destruct(Yggt z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(history_created_modify_commit z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End QcZm.
Module QcZn.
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
Import Qjr QaD Qec QbZd QbZ Q00 QT QU Qan Qf8 QbF Qx7 Qai QJ QgY QcOu Qnu QY Qbh QaJ QaR QN QG Qby QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiEP s bs tx key ->Ya s(strlit "addr")key -> (Yak s bs pl rows n bo arr tx log builder msg fence first/\Yb0 s bs tx) ->forall X,Y7 s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yet s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QbZd.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM(proj2 Ix)Lo)|now left]. }
destruct(Ygo s bs tx key(proj2 Ix)L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yak t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first O/\frozen O bs s t).
{ refine(YMw input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\ Y7 u bs tx msg fence first O/\frozen O bs s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycu u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya0 u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(YuI u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key(YoZ s en tx 8 20 key Fr TxKey) (YoZ s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End QcZn.
Module QcZo.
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
Import QfZ QQ0 Qvv Qbg4 QbfU Qdl QD8 QbZ QeA QT QDz QU QcLe Qan QaF Qah Qtt QQ QbF Qac Qai QJ Qab Qaj QY QN Qc5 QG Qau Qby Qae.
Import ReceiptHistoryCoveredTransfer QcZm ReceiptHistoryRelocationStep QcZn QaE Qaz QaR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_indexed_commit input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycp bs tx msg fence first en addr ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->history_relocation_step log en t bs tx msg fence first.
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))as Me.
destruct(YM0 input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Ynu tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(history_covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(history_created_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem history_nonce_word(X:word 64->N->Prop)base len watch input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Y7 s bs tx msg fence first X ->X base len ->YD base len watch ->w2n log+YP<=w2n base ->w2n(YE bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory t watch=memory s watch.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time RX Reg Cell JL BL WL WH.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ycb s z bs tx msg fence first/\ memory z watch=memory s watch).
{ intros g z val At E Arg Get.
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Created). }
pose proof(proj1(proj2 L))as ReadIx.
pose proof(transfer_getter_tracked input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Get ltac:(lia)Floor ca(YwL bs tx msg fence first g ca Kg ReadIx)Arg(conj(proj1 L)ReadIx)X(Ya0 s g _ _ _ _ _ E X RX)watch(conj WL(ex_intro _ base(ex_intro _ len(conj Reg Cell)))))as W.
assert(Both:Tables z/\Ycb g z bs tx msg fence first/\ (forall a,YD msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YP6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZU input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- split;[|rewrite W,(f_equal memory E:memory g=memory s);reflexivity].
exact(Yfr s g z _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(YggU s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Wz).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yv4 z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(history_indexed_commit input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v D Root Path New Ju A Ku Body)as Keep.
pose proof(proj1(Yv4 z u _ _ _ _ _ hp top Frame X(Rz X RX)))as Ru.
rewrite(f_equal memory End:memory t=memory last),(proj2(Keep X Ru)base len Reg(conj JL BL)watch Cell).
rewrite(table_older_words _ _ _ _ Frame watch);[exact Wz|].
destruct Live as(h&_&_&_&Ptr&_&_&_&TF&FM&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yn in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
lia.
Qed.
End QcZo.
Module QcZp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QtD QaD Qio QbV QfK Qb5 Qas QeH Qb4u Qdv QeB QeR QQ QJ QAq QcG QazI Qw2 QWs Qbh QaJ QN Qau Qaz Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yifn {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->let Live:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yav u in Live s ->Live t.
Proof.
intros M Gl Dom Byte W Sub End(_&_&_&TxEnd&Low)Live(Reg&Links).
assert(Keys:forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros;now rewrite Gl).
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YIA s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply Yk3;lia).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
split.
2:{ refine(YN7 s t bs tx msg fence first hp hp owns(YE bs)64(w2n bs)G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,Ydn s hp owns items ->forall a,Yi1 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YD in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yerk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YU in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcE s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YBr s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yere s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Yon _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Ywb s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YD in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Ydw s hp ix b len Ready Seg).
unfold YD in C;apply W;lia.
Qed.
End QcZp.
Module QcZq.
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
Import Qb9Z Qbm Q0I Qdq QT QU Qwr QQ QcF Qae2 Qs2 Qb8x Qbh QN Qau Qat QaT Qae Qa9 QbE Qa0 QcU.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
Import QbOC Qb5 Qev Qag QeR QcXL QkD QcSS QcG QazI Qcp.
  Theorem Yifo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)r hp key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yav s ->YfH dir(w2n arr+128) (w2n tx)owns s ->warm_binding s msg r ->YaT s hp r ->Yn s hp ->Yfx6 r hp key ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav t/\YfH dir(w2n arr+128) (w2n tx)owns t.
Proof.
intros BsOwn TxOwn FenceOwn M(Group&Catalog)Links Covered Slot Row H Q ArgD Key Val Run.
destruct(Yfx7 s t bs tx msg fence first r hp key value ret owns BsOwn TxOwn FenceOwn M Group Slot Row H Q ArgD Key Val Run)as(Post&W&_&top&Pt&Grow).
pose proof Group as(h0&old&fresh&warm&L).
change(YIA s bs tx msg fence first h0 old fresh warm owns)in L.
pose proof L as(Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
pose proof(Ydo s hp h0 H Ptr)as E;subst h0.
destruct(Yfx5 s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybv s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Yba s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
assert(Cold:forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(q&b&len&Iq&Seg&Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold YD in*;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yo r<>Yo q)by(intro Bad;exact(Yf16(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Ylk s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run b len a Low Size End(proj1(YfV _ _)Peer b len Seg)Cell). }
pose proof(YEl s t ret M Run)as Names.
assert(Account:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts")).
{ refine(Yao(strlit "bal_accounts")Yht _(setter,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
pose proof(Names(Yag false)ltac:(cbn;tauto))as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Covered as(h&parts&records&zones&ix&P&Frozen&Areas).
pose proof(Ydo s hp h H P)as Eq;subst h.
split;[split;[exact Post|]|split].
- refine(YiZc s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix M Catalog L Cold Pt Grow Account Name Dom Byte Frozen _).
intros b len Pick a C;exact(W b len a(proj1(Areas b len Pick))C).
- exact(YiMz s t bs tx msg fence first hp top old fresh warm owns L Cold Pt Grow(eq_trans(Names _(or_introl eq_refl))Bs)(eq_trans(Names _(or_intror(or_introl eq_refl)))Ts)Dom Byte Links).
- refine(covered_step dir(w2n arr+128) (w2n tx)owns s t hp top parts records zones ix Covered Frozen M H Pt Grow Dom Byte Account Name _).
intros b len Pick a C;exact(W b len a(proj1(Areas b len Pick))C).
Qed.
End QcZq.
Module QcZr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QkZ QaB QiD QbIM Qas QZ QT QU QCk Qco Qaa Qap QaG QQ Qbu Qbr Qab Qbv Qbj QkB QN Qat Qc9 Qjf Qae QcU Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Import QcZq QcG QkD QkS QfL Qcp.
Section Warm.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let Active:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Lemma warm_frame s t:Yj t=Yj s ->Active s ->Active t.
Proof.
intros Same(Reg&Links&Read).
exact(conj(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg) (conj(Ycc s t Same Links)(Yo8 _ _ _ _ s t Same Read))).
Qed.
Lemma Yifp(s t:state 64 F)ev r hp addr ret:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->w2n Yy<=w2n addr ->w2n addr+Yaw r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(warm_frame fin t(eq_trans EndFrame Inner)).
pose proof(warm_frame s en eq_refl Init)as(Reg&Links&Read0).
exact(Yifo en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r hp addr(n2w 1)rv BsR TxR MsgR Men Reg Links Read0(or_introl S152) (Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp(or_introl(or_intror(conj High Fit)))eq_refl eq_refl eq_refl SetCall).
Qed.
Lemma Yifq(s t:state 64 F)ev r hp addr c ret:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->w2n Yy<=w2n addr ->w2n addr+Yaw r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(warm_frame u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(warm_frame fin u Inner).
exact(Yifp en fin ev r hp addr rv Fr M Ev S168(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(warm_frame s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.
Lemma Yifr(s t o:state 64 F)root stack ev rec tail l(builder:Qas.builder_region)a b c ck:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(Yyb ck,s)=(None,t) ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros M Original Name C0 E BsR TxR MsgR Init.
pose proof Original as(N&Ix&LF&LH);pose proof Name as Addr;pose proof C0 as C.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(warm_frame z t Ft).
exact(Yifq en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR(warm_frame s en eq_refl Init)).
Qed.
End Warm.
End QcZr.
Module QcZs.
Import Q0I Qag QhO Qev Qb5.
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
Import extra.
Import alist.
Import list.
Import QaD Qio QbIl QbOC QEo QjU Qb2 QZ QT QEW Qx5 Qeu FirstDirectRows QwW QFl Qap QsI QJy QQ Qba Qhl Qbe Qax Q8c QaC QJ Qab Qbv QkM QaJ QN Qat SiteTracker Qaz Qbz QIJ QaT Qae QaA.
Import QC5.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcZp QcZq QcZr QcXJ QkD QcG Qcp Qdv Qas QfL.
Lemma Yifs {F}(c t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws dir floor packet bytes(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in 216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->Yak c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) -> (forall x len,YS bs pl rows n bo arr tx log builder fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall p len,sel p len ->owns p len) ->let Active:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)sel s in Active c ->Active t.
Proof.
intros builder Floor M Fr Ev Sk Car Links Order Rx Run Sub Early Journal Incl Active(Rc&Lc&Reads).
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCn in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBt c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbP _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeXK x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yo b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yo b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y82 x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)by exact(YgW z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YWl e hp fl ev msg old fresh warm a b _ Wm Gr(Yi5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yl e msg 160=Word(Yo b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
assert(Q:Yfx6 b hp(YE bs)).
{ right;refine(Yecq hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yj(YcX c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Ie:Active e).
{ destruct(Yifn c e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes M G1 D1 B1(fun ptr W=>U1 ptr W)Sub Early Journal(conj Rc Lc))as(R&L).
refine(conj R(conj L(YPz dir tx(w2n arr+128)sel c e M Reads _ D1 B1 _ _ _))).
- intros h H;exists h;split;[exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))G1)H)|lia].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))G1).
- exact(f_equal(fun g=>FLOOKUP g(Yag false))G1).
- intros p len O Lo Hi x(Lx&_);apply U1;right;lia. }
destruct Ie as(Re0&Le&Read).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(Yifo e u2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns b hp _ _ v2 BsO TxO FenceO Me Re0 Le(YPA e dir _ _ sel owns Incl Read) (or_intror Field)Tb2 Hp Q T K V Run2)as(Ru&Lu&Cu).
destruct(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u2 _ Final(conj Ru(conj Lu Cu)))as(Rf&Lf&_).
refine(conj Rf(conj Lf(Yo8 _ _ _ _ u2 _ Final _))).
destruct(Yfx7 e u2 bs tx msg fence first b hp _ _ v2 owns BsO TxO FenceO Me(proj1 Re0) (or_intror Field)Tb2 Hp Q T K V Run2)as(_&Words&_&top&Pt&Grow).
pose proof(YEl e u2 v2 Me Run2)as Names.
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)sel e u2 Me Read _ Dom Byte _(Names(Yag false)ltac:(cbn;tauto))_).
- intros h H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;exists top;auto.
- refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_htab_set,e)(proj1 Me)_ _ _ Run2);vm_compute;reflexivity.
- intros p len O _ _ x Cell;exact(Words p len x(Incl p len O)Cell).
Qed.
End QcZs.
Module QcZt.
Import QaD QfL Qas Qab Qne Qlj QC5.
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
Import Qio QbO3 Qas QT QU QME Qwr QwW QnC QgJ QQ Qbe Qac Qk2 Qaf Qaq QbME QJ QN SiteTracker QG Qaz QaA QanS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import list.
Import alist.
Import Q3K Q41 Qdv QcG QkS Qcp Qek Qio QcH QaT Qa0 Qb3 Qau.
Import alignment.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Lemma Yvf(s t:state 64 F):Yj t=Yj s ->G s ->G t.
Proof.
intros Same(R&W);split;[exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(Ycc s t Same W)].
Qed.
Lemma Yift(s:state 64 F):G s ->Ycg 52 owns(YE bs).
Proof.
intros(R&_).
set(key:=YE bs).
assert(Own:owns key 64)by(apply Cover;left;left;apply Qio.active_key_region).
pose proof(proj1 R)as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
split;[exact Fit|].
assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YD;rewrite(YoW key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem Yifu(start u t:state 64 F)f rest ret:let args:=Yfwr::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->Ya u(strlit "k")(YE bs) ->YbC u log ->G u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site M At Kind Key Names Gu Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(proj1(proj1 Gu))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YeVt u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfwq u f Yfwr rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yvf u en eq_refl Gu)as(Reg&Links).
apply(Yvf z(empty_locals(set_locals(locals u)z))eq_refl).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qk2.call_child _ _ _ _ _ _ _ Here En))as Visit.
set(spec:=Build_record_table 64 52 56 8).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
assert(Mut:~List.In(record_offset spec)[8;24;40;56])by(vm_compute;intuition discriminate).
destruct Kind as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVv)as ->.
destruct(YfrR false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
destruct(YiYv en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab(YE bs)val v(path_mapped _ _ _ _ M Visit)Cover Names Bounds Member(N.le_refl _)Slot Mut(Yift u Gu)T K V Reg Body Links)as(R&W&_);exact(conj R W).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVw)as ->.
destruct(YiYt en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab(YE bs)v(path_mapped _ _ _ _ M Visit)Cover Names Bounds Room Member Mut Slot T K Reg Body Links)as(R&W&_);exact(conj R W).
Qed.
End Driver.
End QcZt.
Module QcZu.
Import QaD Qas Qab QAq Q4S QFo Qby QcZt QC5.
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
Import Qio Qbt Qbf QaB QbIo QbFi QeS Qas QT QU Qyx Qeu QME Qwr QwW QnC QgJ QQ Qba Qbe Qax Qac QJV Qk2 QJ QY QN SiteTracker QG Qaz Qbz QIJ Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import list.
Import alist.
Import Qdv QcG Qcp Qio QaT Qb3.
Import alignment.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Theorem Yifv(start e t:state 64 F)ret:mapped start ->reached QG.entry_call start YAC e ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->sok(params(strlit "set_transient_storage"))e ->YbC e log ->G e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M0 At(Early&After)KeyGap Sk So Names0 Init Run.
pose proof(proj1(proj1 Init))as R.
pose proof Bounds as(_&JB&BA&AT&_).
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YAC Yh guestFn_set_transient_storage body]in Run.
destruct(Yxm YAC e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVz)as ->.
destruct(YjU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YGf(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(Own:owns(YE bs)64)by(apply Cover;left;left;apply Qio.active_key_region).
assert(Gx:globals x2=globals e)by exact(eq_trans G2 G1).
assert(N2:YbC x2 log)by(unfold YbC;rewrite Gx;exact Names0).
assert(ScratchRoom:w2n(YE bs)+52<=w2n arr+128)by lia.
assert(R2:G x2).
{ split.
- exact(Yhop e x2 bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns(YE bs)52 M(proj1 Init) (or_intror(conj eq_refl(conj eq_refl ScratchRoom)))Early ltac:(lia)Own Gx(eq_trans Dom2 D1) (eq_trans B2 B1)W).
- refine(YN7 e x2 bs tx msg fence first h h owns(YE bs)64 0 R Hp ltac:(unfold Yn;rewrite Gx;exact Hp) (N.le_refl _) (or_intror(conj Early After)) (or_introl Own)_ _(eq_trans Dom2 D1) (eq_trans B2 B1) (N.le_0_l _) (or_introl eq_refl)_(proj2 Init)).
+now rewrite Gx.
+now rewrite Gx.
+intros a _ _ Away;apply W;lia. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-G ?last=>apply(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t2 last eq_refl)end.
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Yifu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x2 t2(strlit "jdel") []ret M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)K2 N2 R2 Ey).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yed _ _ _ _ _ _ _ _ Yey D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(Yd8(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&AllocRoom&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(AllocRoom Hi);change(w2n(n2w 32:word 64))with 32 in AllocRoom.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaG(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeTd _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Ypo in D.
injection D as<-;injection E as<-;apply YeLJ;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(top:=Yac h(n2w 32))in*.
assert(G5all:globals x5=globals x2|+ (strlit "heap_ptr",ValWord top))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(Step:table_heap_frame x2 x5 h top).
{ constructor.
- unfold Yn;rewrite Gx;exact Hp.
- unfold Yn;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold top,Yac;apply aligned_align.
- lia.
- apply RestG;discriminate.
- apply RestG;discriminate.
- exact(eq_trans D5 D4').
- exact(eq_trans B5 B4).
- exact Keep. }
assert(R5:G x5).
{ split.
- refine(YhJ x2 x5 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes h top(path_mapped _ _ _ _ M(Y8 _ _ _ _ L2)) (proj1 R2) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Step _ _);apply RestG;discriminate.
- exact(YtH x2 x5 bs tx msg fence first owns h top(proj1(proj1 R2))Step(proj2 R2)). }
assert(N5:YbC x5 log).
{ unfold YbC;rewrite !RestG by discriminate;exact N2. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
lazymatch goal with|-_/\Yav ?last=>apply(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t4 last eq_refl)end.
exact(Yifu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x5 t4(strlit "jset") [Var Local(strlit "v")]ret M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)K5 N5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Driver.
End QcZu.
Module QcZv.
Import Qas.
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
Import extra.
Import alist.
Import list.
Import QaD QbIl QbIm QbIn QT Qx5 FirstDirectRows QwW Qap QgJ QaV QsI Qj7 QcJy QdJ QQ Qba Qhl Qbe Qf2 Qac QdF Qaq QJ Qab QkM QaJ QN Qat SiteTracker Qaz Qbz QaT Qae.
Import QC5.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcZp QcZs QkD QcXJ QcZt QcZu QcG Qcp Qdv Qb3 Qlj QAq Qb4w QeK QaJ Qab.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Variable sel:word 64->N->Prop.
Hypothesis Incl:forall b len,sel b len ->owns b len.
Let Read:=YfH dir(w2n arr+128)(w2n tx)sel(F:=F).
Theorem Yifw(h x z:state 64 F)ev rec kb a b site f args body ls rt r:let builder:=BuilderKeyBuffer buf in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->Yhyk f=true ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n(YE bs)+64<=w2n arr+128 ->f<>strlit "get_storage" ->qbb h ev rec x ->G x ->Read x ->G z/\Read z.
Proof.
intros builder M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Early OtherFn Bank Rx ReadX.
pose proof Bounds as(Before&JB&BA&AT&AF).
assert(Sub:forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len)by(intros p len O;apply Cover;now left).
assert(RM:Yak x bs pl rows n bo arr tx log builder msg fence first)by(exact(YeA x bs tx msg fence first _ owns(proj1(proj1 Rx))Sub)).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Above:globals z=globals x -> (forall p,w2n arr+128<=w2n p ->memory z p=memory x p) ->Read z).
{ intros Gl Words;refine(YPz dir tx(w2n arr+128)sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold Yn;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y(Ly&_);apply Words;lia. }
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Y8 _ _ _ _ At))as Sx.
unfold Yhyk in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Yxe guestFn_op_sload h x z site args body ls rt r kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(Gl&W).
split;[|apply Above;[exact Gl|intros p LoP;apply W;right;lia]].
rename W into Words;rename KB into Kgap.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0&os&fs&warm0&H&Al&Max&BL&TL&MF0&Fst&Limit&_).
split.
*refine(Yerm x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n bs) (path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (proj1 Rx)Prefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
*assert(show_fence:w2n fence<=w2n hp0)by lia. refine(YN7 x z bs tx msg fence first hp0 hp0 owns hp0 0(w2n bs) (proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror Prefix)_(proj2 Rx)).
-- unfold Yn;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
- apply bool_decide_spec in Other.
assert(Quiet:YeU f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C Sx ltac:(pose proof(w2n_lt tx);lia)Body)as(Gl&_&_&_&W&_).
split;[exact(Yifn x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes Mx Gl D B W Sub Early Bounds Rx)|].
apply Above;[exact Gl|intros p Low;apply W;right;lia].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Y8S h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x c eq_refl Rx)as Rc.
destruct(Yifs c z bs pl rows n bo arr tx log buf msg fence first ev fl a' b' v ws dir floor packet bytes owns sel ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yi5 x c fl ev a' b' eq_refl Car)L Order(YgW x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body Sub Early Bounds Incl(conj(proj1 Rc)(conj(proj2 Rc)(Yo8 _ _ _ _ x c eq_refl ReadX))))as(R&LinksZ&ReadZ).
exact(conj(conj R LinksZ)ReadZ).
+contradiction.
Qed.
End Driver.
End QcZv.
Module QcZw.
Import Qev Qas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWb QrV Qag Qi9 Qap QAb QaE QaV QQ Qhq Qaq QJ QyE QoQ QN Qdu QG Qae Qak.
Open Scope N_scope.
Import QkF QiM Qat.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QtD Qlj QcZv QcZt QcXJ QkD Qas QcG Qcp Qae Qab.
Import QMm QYe Qb5.
Section Quiet.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun u:S=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yav u.
Let Read:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory).
Definition YGd(x:S):=G x/\Read x.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma Yifx(x y:S):mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yjt ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->YGd x ->YGd y.
Proof.
intros Mx D B Keys W(Rx&C).
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi1D bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
refine(YPz dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia.
Qed.
Lemma Yify x y:mapped x ->YlR x y ->YGd x ->YGd y.
Proof.
intros M(Gl&D&B&W);exact(Yifx x y M D B ltac:(intros;now rewrite Gl)W).
Qed.
Context(cacheTag:YfQ).
Lemma Yifz(start x t h:S)ev rec ws kb X site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t/\(YGd x ->YGd t).
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After((((R&Sx&Bank&Cell) &Layout&High) &Bf&Ba) &Rx).
split.
- exact(YiVq cacheTag start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r Cs Root Here M Fe Gap Enter Body Fl Before After(conj(conj(conj(conj R(conj Sx(conj Bank Cell)))(conj Layout High))(conj Bf Ba))Rx)).
- assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(Yifx x t M Dom Be _ Low).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
+exact(K key A).
+refine(Yao(strlit "bal_accounts")Yht _(Ydm,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(Ydm,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End Quiet.
End QcZw.
Module QcZx.
Import Qb9M Qb9N Qb9B Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv Qmu Q78 QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD Qb3 QJq QlO QqA QeX Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q8w Qb4U Qb43 Qb9A QcU.
Theorem Yig0(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf2P s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yo row=dst/\YaT t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf2R s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf2Q s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yf2O s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&Origin&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YDc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yo item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YYc t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf1k s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yl in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yo item))in Same;congruence.
+unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcP parts records zones packet(w2n stop-w2n packet) ->YcP more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yepj s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YD in*;lia].
Qed.
End QcZx.
Module QcZy.
Import QkM QfZ Qdl QbZ Q9Y QfL QcZx Q7P Qbjw Qb9N QmG QAq Qb9P Qcp.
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
Import Qas Qat Qa0 QfS Qae QaD QaT Qa9 QU QQ QT QJ QZ QaQ Qb5 QaE QiN QdO Qb3h QcG Q2G Qac Qab QkS Qb4a QJX QJs QlH Qb3 Qaa.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem Yig1 {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->(Ycv bs key \/Yci s bs tx msg fence first key) -> (forall b len,base b len ->owns b len) ->reg s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Yav s ->reg t/\Yav t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
pose proof Ptr as H.
destruct(Yzr entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yzb entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Y2i commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Yeq4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->Yl en tx i=Yl s tx i).
{ intros i Bound;unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yl en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In Yxp tx_rows)by(unfold Yxp,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(L:Yav en).
{ refine(YN7 s en bs tx msg fence first h top owns log YP 0(proj1 R)H Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Entries:Ycb s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/owns b len).
refine(Yen en bs tx msg fence first both extra(fun b len I=>or_introl I)_).
exact(YZm s en bs tx msg fence first h top both log(YrV s bs tx msg fence first extra owns Rt(proj1 R))H Top Al Span Before After(or_intror Jown) (Nm _(or_introl eq_refl))(Nm _(or_intror(or_introl eq_refl)))Dom Byte Write). }
assert(Qen:(Ycv bs key \/Yci en bs tx msg fence first key)).
{ destruct Q as[Sep|New];[now left|right;exact(Yca s en _ _ _ _ _ _ Entries New)]. }
assert(Query:Yf2P en tab key).
{ pose proof(proj1 Ren)as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Te&_).
destruct(proj1(proj2(L bs tx Bs Te))Yxp Member)as(hr&r&Pr&Sr&Tr).
change(Yl en tx 16=Word(Yo r))in Sr.
assert(A:Yo r=tab)by congruence.
exists hr,r;exact(conj Pr(conj A(conj Tr(account_query en bs tx msg fence first owns tab hr r key(proj1 Ren)(proj1(L bs tx Bs Te))Qen Field Pr A Tr)))). }
destruct(Yig0 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop Yxp tab key val v owns Base Me Ren Member ltac:(cbn;tauto||intuition discriminate)Query Field T K V Exec)as((hi&row&Hp&Address&New) &Rfin&Cells).
split;[exact(YgR fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
apply(Ycc fin t End).
exact(Yf2W en fin bs tx msg fence first owns false Yxp tab key val v(proj1 Ren)ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Field Me T K V(or_introl Query)Exec).
Qed.
End QcZy.
Module QcZz.
Import QcZy QcX5 Qbjy QmG QG QY.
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
Import alignment.
Import panLang.
Import QaD QfL Qas QT QJX QJs QU Qdv Qb3 QQ Qac Qek QJ QaU QFo Q3K QcG QkS Q1Z QPC Qae Qby Qa0 QFq Qcp Qab QbLy QbMe Qad.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Yig2 input ctxt s0 k en t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)commit en ->let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->(Ycg 20 owns key \/Ycv bs key) -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbW bs tx log bo arr floor ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->reg t/\Yav t.
Proof.
intros D Root base reg Map Key Q Base Room(J&Cap)Geo Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s=>reg s/\Yav s).
refine(Y3J en t P ret Map Run _ _ _(conj Init Links)).
- intros s z E(R&W);split;[exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s z E W).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YtH s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval(R&W).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yzb en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym2 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct Q as[Q|Sep].
2:{ destruct Geo as(Lo&Hi&Arr&Tx&Floor).
exact(Yig1 en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map At Key(or_introl Sep)Base R Lo ltac:(lia)ltac:(lia)ltac:(lia) (proj1 Names)(proj2 Names)Eval W). }
destruct(YiYv u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Y1l tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,Y1l;cbn[List.In];tauto)ltac:(unfold Y1l;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
exact(conj Rt L).
+pose proof(Ym2 en u commit clear_storage(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
pose proof(proj1 R)as(h&_&_&_&_&_&_&Gap&_&_&_&_&Bs&Ts&_).
destruct(Ygqy input ctxt s0 k u clear_storage u bs tx log D(reached_trans _ _ _ _ _ _ Root At)(reached_root _ _)Bs Ts(proj1 Names)Gap)as(Buf&End).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
exact(proj1(history_clear_word u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value(path_mapped _ _ _ _ Map At)Base Room Names Geo Buf ltac:(lia)Yy(or_intror(N.le_refl _))R Eval ltac:(lia)W)).
Qed.
End QcZz.
Module Qca0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb4A Qc7 Qb4B QUz Qdx QbK Qbf Qdb Qaj Qab QJ Qaq QaU Qbo QaV Qf5 QQ QG Qaf Qac Qby Qae QcG QN QT Q2H Qb4R QCa QRj QdF Qak Qa4 ProtectedGlobal QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q9K.
  Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses(Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).
Theorem Yig3(root:prog 64) (Checked:Yfm YmL(phrase_tree_check YWC Yepb 7)root=true) (Q:state 64 F->Prop)t rv: (forall s z h top,registered s ->table_heap_frame s z h top -> (memory z=memory s \/(reached root entry(Yh guestFn_acct_empty)s/\ exists v,evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) -> (forall site f args x body ls rt r z,f=strlit "htab_set" ->reached root entry site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->registered call ->Q call ->Q z/\registered z/\forall a,watch a ->memory z a=memory call a) -> (forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->Q x ->Q z) ->mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->lower<=clock t ->(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->registered x ->registered z/\forall a,watch a ->memory z a=memory x a) ->registered entry ->Q entry ->Q t/\registered t/\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time Witness Init InitialQ.
set(P:=fun s:state 64 F=>Q s/\registered s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte(Observe& (Gr&Cat) &W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h(conj Gr Cat)Fr(or_introl Mem)Observe)|].
split;[refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms(conj Gr Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,Yepb f=true ->reached root entry site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut(Observe&Reg&W).
unfold Yepb in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter||apply bool_decide_spec in Storage.
+destruct(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)as(Obs&R&K).
split;[exact Obs|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "ws_storage_root_of")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(Ybz root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Witness _ call z v(or_intror eq_refl)Root Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ call z v(or_intror eq_refl)Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "acct_empty")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(Ybz root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Y5f(w2n h)call z _ Mx(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Ev I)as(top&Top&Grow).
destruct(Y5e call z _ Mx(ex_intro _ h(conj Ptr Al))Ev I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbU k _(YbM k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 Mx)Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame(or_intror(conj Inside(ex_intro _ v Ev)))Observe)|].
split;[refine(YhJ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite<-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,YWC q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->YaX r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut(Observe&Reg&W);apply Y4P in Match;subst q.
destruct(Y6O x z r(YN _ _(proj1 M)_ _ At)Ev Flow)as[v ->].
destruct(Witness _ x z v(or_introl eq_refl)At Ev Cut Reg)as(R&K).
split;[exact(WitnessQ _ x z v(or_introl eq_refl)At Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:Yez root entry P root).
{ apply(Y3E root entry P YmL(phrase_tree_check YWC Yepb 7)root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms(YdJ no_reads Yh3 p Pure s z o(proj1 Ms)Ev)D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(Ybz root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(Yep6 root entry P lower YWC Yepb M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia) (Same x(set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl)))Run I).
Qed.
End Registration.
End Qca0.
Module Qca1.
Import QcG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QbNf QbNh Qbm Q0I Qb5 Qas Qmu QeX Q78 Qdq QZ QT QU Qb3 Qaa Qc2 QQ QBC Qbi QbO QqA QaJ Qau Qat QhP QaT Qae Qa9 QbE Qa0 QbNg.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yig4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YbK s bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet(w2n stop-w2n packet) ->Yfw6 s bs tx dst ->Yfw1 s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YbK t bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet(w2n stop-w2n packet) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat)Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yfw8 s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Packet&IndexGap).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
- destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Yfw7 s bs tx dst old fresh Block Tx Slot)as(front&item&post&ListEq&Di&WhichItem&Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(Yfw3 s hp owns extended item key(fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence)RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yfw5 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit(Strong item Item WhichItem) (YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
destruct(Replace arrays)as(oldNew&freshNew&NewList&Bind&FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YDc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
destruct Packet as((p&size&Cover&L&R) &Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
Qed.
End Qca1.
Module Qca2.
Import QaV Qaq.
Import List.
Import Qad Qb3.
Import ListNotations.
Import Qau QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qdt Qbm QT QU Qb4X QcK QQ Qac Qek QdF Qb9P QN QaT Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QaD QbNf QbNg Qb9N Qb9M Qas QZ Qca1 QcG QaR Qat QbE Qa0 Qcp Qfu QcF QZn.
  Lemma Yig5 {F}(s:state 64 F)bs tx msg fence first owns dst key:Y7 s bs tx msg fence first owns ->Yav s -> (Yl s tx 8=Word dst \/Yl s bs 72=Word dst) ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->Yf2P s dst key.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Links Slots Hi Fit.
destruct(Links bs tx Bs Ts)as(_&Fields&hb&br&Pb&Sb&Rb&Wb).
destruct Slots as[T|B].
- set(spec:=Build_record_table 8 20 24 32).
assert(I:List.In spec tx_rows)by(left;reflexivity).
destruct(Fields spec I)as(h&q&P&S&Tr).
change(Yl s tx 8=Word(Yo q))in S.
rewrite S in T;injection T as<-.
destruct(Ybv s tx tx_rows fresh spec Tx I)as(pre&r&post&Eq& (_&Field) &Width&_).
change(Yl s tx 8=Word(Yo r))in Field.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Yba s hp h r q(proj1(proj1 Gr r In))(proj1 Tr));congruence).
subst r;exists h,q;split;[exact P|split;[reflexivity|split;[exact Tr|left;split;[exact Hi|now rewrite Width]]]].
- rewrite(proj2 Sb)in B;injection B as<-.
exists hb,br;split;[exact Pb|split;[reflexivity|split;[exact Rb|left;split;[exact Hi|now rewrite Wb]]]].
Qed.
Theorem Yig6 {F} deploy(Source:YYH deploy)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)arg:mapped en ->(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")arg -> (forall(call:state 64 F)dst,Y7 call bs tx msg fence first owns ->Yav call -> (Yl call tx 8=Word dst \/Yl call bs 72=Word dst) ->Yf2P call dst arg) ->forall site args x body ls rt r z,reached deploy en site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YbK call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav call ->Yav z/\ YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall b len a,owns b len ->Qau.YD b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(Ybz deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Yepu deploy en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y7l deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_introl Slot))as Q.
split.
+exact(Yf2W call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+refine(Yig4 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns Sub Mx Live _(Yfw2 call owns dst arg Q)Dst Key Val Ev).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as<-;pose proof(Y7l deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_intror Slot))as Q.
split.
+exact(Yf2W call z bs tx msg fence first owns true YaL dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+exact(Yig4 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns Sub Mx Live(or_introl Slot) (Yfw2 call owns dst arg Q)Dst Key Val Ev).
Qed.
End Qca2.
Module Qca3.
Import HostMemory.
Import Qb9N QZ Qad Qca0 Qca2 Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qas QT QU Qb4X Qb3 Qan Qah QQ Qac Qai QJ QAq QcSN Q9K QcG QkY QY QaR QN QG Qby QdZ Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcHE QcHF.
Section ReadLinks.
Variable deploy:prog 64.
Theorem Yig7(Choice:YYH deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key -> (forall(call:state 64 HostMemory.HostMemory)dst,Y7 call bs tx msg fence first owns ->Yav call -> (Yl call tx 8=Word dst \/Yl call bs 72=Word dst) ->Yf2P call dst key) ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav en ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(Yig3 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcHF.pre_getter_checked])Yav mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf2F s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
destruct(Yig6 deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L&R&_).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiMb child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
Theorem Yig8(Choice:YYH deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav en ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Hi Fit Init Links.
refine(Yig7 Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key _ Init Links).
intros call dst R L S;exact(Yig5 call bs tx msg fence first owns dst key R L S Hi Fit).
Qed.
End ReadLinks.
End Qca3.
Module Qca4.
Import List.
Import ListNotations.
Import QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qbm QT Qb4X QcK Qek QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QbNg Qb9N Qb9M Qas QZ Qca1 QcG QaJ Qat Qae Qa0 Qcp Qfu QZn.
Import QTe QEb Qca2 Qf8 Qaz QmG.
  Lemma Yig9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first dst key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->w2n(YE bs)+59<=w2n tx -> (Yl s tx 8=Word dst \/Yl s bs 72=Word dst) ->Ycv bs key ->Yf2P s dst key.
Proof.
intros R Links Gap Slot Sep.
assert(Key:Yet s bs tx key).
{ destruct Sep as[Low|Hi];[|now left].
exact(Yp0 s bs pl rows n bo arr tx log builder msg fence first key(Yu6 s bs pl rows n bo arr tx log builder msg fence first R Links Gap)Low). }
destruct Key as[(Hi&Fit)|((h&a&H&A&Ra&_&Ka) & (k&b&K&B&Rb&_&Kb))].
- exact(Yig5 s bs tx msg fence first _ dst key R Links Slot Hi Fit).
- destruct R as(hp&os&fs&ws&P&Al&_).
unfold Yn in H,K;rewrite P in H,K;injection H as<-;injection K as<-.
destruct Slot as[T|T].
+exists hp,a;split;[exact P|split;[pose proof(proj2 A);congruence|]].
exact(conj Ra(Yf2M true s hp a key Ra Al Ka)).
+exists hp,b;split;[exact P|split;[pose proof(proj2 B);congruence|]].
exact(conj Rb(Yf2M true s hp b key Rb Al Kb)).
Qed.
End Qca4.
Module Q3d.
Import QU Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QT Qb3 Qan Qah QQ Qac Qai QJ Q4y Q0o Q08 QcG QkY QN QG QdZ Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfZ QbZ QeK QcH Qek Qau Q08 Q0o QcG QaR Qcp.
Import alignment.
Lemma YigA {F}(s:state 64 F)bs tx msg fence first addr owns:Y7 s bs tx msg fence first owns ->owns addr 24 ->aligned 3 addr ->Ycg 20 owns addr.
Proof.
intros(hp&os&fs&wm&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Own Al.
destruct(Bounds addr 24 Own)as(_&_&Hi).
assert(Fit:w2n addr+20<=dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Fit|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
intros a(j&J& ->);exists addr,24;split;[exact Own|].
unfold YD;rewrite(YoW addr 20 j Fit J).
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n addr+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n addr+j)8 ltac:(discriminate));lia.
Qed.
  Theorem YigB input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yci en bs tx msg fence first key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav en ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg(Al&_&X&RX&Address) (Reg&Cat)Links.
set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yi6 en bs tx msg fence first owns X Reg RX)as Both.
pose proof(YigA en bs tx msg fence first key wide Both(or_intror Address)Al)as Query.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(B:wide bs 80)by(left;apply Included;left;left;left;left;auto).
assert(T:wide tx 72)by(left;apply Included;left;left;right;auto).
destruct(YiMe _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p len R=>or_introl(Included p len R)) (ex_intro _ key(conj Arg Query)) (YiMf _(or_intror(or_introl eq_refl))en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)B T Arg Query) (conj Both Cat)Links)as((Rt&Ct) &Lt).
exact(conj(conj(YeA mid bs tx msg fence first owns wide Rt(fun p len R=>or_introl R))Ct)Lt).
Qed.
End Q3d.
Module Qca5.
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
Import QaD QfL Qb5 Qas QZ QT QJX QJs QU Q2G Qb3 Qaa QaE QQ Qac Qek QJ QAq Qb9P QcG Qb4a QlH Qae Qa0 Qcp.
Open Scope N_scope.
Import alignment.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem YigC {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->reg s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Yav s ->Yav t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(Yzr entry s tx(proj1 M)At Ts)as(tab&arg&val&_&Slot&Tab&Key&Value).
pose proof(Yzb entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Y2i commit entry s t h log tab key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Yeq4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->Yl en tx i=Yl s tx i).
{ intros i Bound;unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yl en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In Yxp tx_rows)by(unfold Yxp,tx_rows;cbn[List.In];tauto).
apply(Ycc fin t End).
refine(Yf2X en fin bs tx msg fence first owns false Yxp tab key val v(proj1 Ren)ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)_ ltac:(intro FalseEq;discriminate FalseEq)Member Field(path_mapped _ _ _ _ M Visit)T K V(proj1 Q)(proj2 Q)Exec).
refine(YN7 s en bs tx msg fence first h top owns log YP 0(proj1 R)Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia.
Qed.
End Qca5.
Module Qca6.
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
Import QaD QfL Qas QZ QT QU Q2G Q3u Qb3 QaE QQ Qac Qek QJ Qab Qaj QFo Qca5 Q7P QcG QkS QPC Qae Qby QFq Qcp QxM.
Open Scope N_scope.
Import alignment.
Import panLang.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem YigD {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->Yav en ->commit_rows t tx fence/\reg t/\Yav t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo J Cap Init Rows Run Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence/\reg s/\Yav s).
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(Ycc s z E W). }
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((S&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YFx s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(YtH s z bs tx msg fence first owns h h(proj1 R)Fr W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym2 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
destruct(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
exact(YigC en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])Eval W).
- pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y3J en t P ret Map Run Lift Same Writers(conj Rows(conj Init Links))).
Qed.
End Qca6.
Module Qca7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q9K QcG QaR Q5u Qb4W Q0I Qek QaD Qb3 Qas Qac QQ QhA Qdt QzT QaT Qbm Qa0 QJ Qaf QY Qaq QU QN QT Qau QdF Qak QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qb41 QDI Qkl QcT Qav Qb4X Qca2.
Local Abbreviation optional_body:=(Yh guestFn_get_account_optional).
Lemma YigE {F}(en u:state 64 F)key actual:code en=Yi ->Ya en(strlit "addr")key ->reached optional_body en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygm YGh(fun _=>false)YJi Decl Parents optional_body en u setter C ltac:(reflexivity)ltac:(reflexivity)At eq_refl)as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaR _ _(proj1 deploy_reads_only)optional_body en site x C ltac:(first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(YeoW optional_body en key C ltac:(first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold YeoH in Mark;destruct site;try discriminate Mark;repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;apply andb_true_iff in Mark as(_&Args);apply YcOW in Args;cbn[YJ]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[table_arguments ?f]=>destruct(YCt x f _ _ _(YN _ _ C _ _ Visit)Enter)as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;cbn[YX8]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.
Theorem YigF {F}(s u:state 64 F):code s=Yi ->reached optional_body s setter u ->exists field holder tab key,(field=QhA.Yt1 \/field=block_reads) /\ YF7 u field holder tab key.
Proof.
intros C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygm YGh(fun _=>false)YJi Decl Parents optional_body s u setter C ltac:(reflexivity)ltac:(reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaR _ _(proj1 deploy_set_sites_checked)optional_body s site caller C ltac:(first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:YcvM args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];change(negb(YcvM args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold YcvM in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:YcOU ?f ?xs=true|- _=>rewrite(YcOW f xs H)in Enter;destruct(YCt caller f setter ls rt(YN _ _ C _ _ Visit)Enter)as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Import QaV Qaq.
Import List.
Import Qb3.
Import ListNotations.
Import Qau QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qdt Qbm QT QU Qb4X QcK QQ Qac Qek QdF Qb9P QN QaT Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import QaD QbNf QbNg Qb9N Qb9M Qas QZ Qca1 QcG QaR Qat Qa0 Qcp Qfu QZn.
  Theorem YigG {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)arg:mapped en ->(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")arg -> (forall(call:state 64 F)dst,Y7 call bs tx msg fence first owns ->Yav call -> (Yl call tx 8=Word dst \/Yl call bs 72=Word dst) ->Yf2P call dst arg) ->forall site args x body ls rt r z,reached optional_body en site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YbK call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav call ->Yav z/\ YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall b len a,owns b len ->Qau.YD b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(Ybz optional_body en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YigF en call(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(YigE en call arg key(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_introl Slot))as Q.
split.
+exact(Yf2W call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+refine(Yig4 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns Sub Mx Live _(Yfw2 call owns dst arg Q)Dst Key Val Ev).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as<-;pose proof(YigE en call arg key(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_intror Slot))as Q.
split.
+exact(Yf2W call z bs tx msg fence first owns true YaL dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)Slot Mx Dst Key Val(or_introl Q)Ev).
+exact(Yig4 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns Sub Mx Live(or_introl Slot) (Yfw2 call owns dst arg Q)Dst Key Val Ev).
Qed.
Import HostMemory.
Import Qb9N QZ Qca0 Qca2 Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qas QT QU Qb4X Qb3 Qan Qah QaV QQ Qac Qai Qek Qaq QJ QAq QcSN Q9K QcG QkY QY QaR QN QG Qby QdZ Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Theorem YigH input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start optional_body en ->reached QG.entry_call start optional_body en ->evaluate(optional_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key -> (forall(call:state 64 HostMemory.HostMemory)dst,Y7 call bs tx msg fence first owns ->Yav call -> (Yl call tx 8=Word dst \/Yl call bs 72=Word dst) ->Yf2P call dst key) ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav en ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(Yig3 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)optional_body ltac:(vm_compute;reflexivity)Yav mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf2F s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
destruct(YigG en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L&R&_).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiMb child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
End Qca7.
Module Qca8.
Import QZ QmG Qb9N.
Import HostMemory.
Import QU Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QT Qb3 Qan Qai QJ Q4y Q3F QcG QkY QN QG Qaz QdZ Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfZ QbZ QeK QcG QaR Qcp.
Import alignment.
Import QTe Qca7 Qca4 Qb9P Qnu.
Theorem YigI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start(Yh guestFn_get_account_optional)en ->reached QG.entry_call start(Yh guestFn_get_account_optional)en ->evaluate((Yh guestFn_get_account_optional),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->Ya en(strlit "addr")key ->(Ycv bs key \/Yci en bs tx msg fence first key) ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav en ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Gap Arg Mode(Reg&Cat)Links.
destruct Mode as[Sep|(Al&Low&X&RX&Address)].
- refine(YigH input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg _(conj Reg Cat)Links).
intros x dst R L S;exact(Yig9 x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key(YeA x bs tx msg fence first _ owns R(fun p len O=>Included p len(or_introl O)))L Gap S Sep).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yi6 en bs tx msg fence first owns X Reg RX)as Both.
assert(Resolve:forall(x:state 64 HostMemory.HostMemory)dst,Y7 x bs tx msg fence first wide ->Yav x -> (Yl x tx 8=Word dst \/Yl x bs 72=Word dst) ->Yf2P x dst key).
{ intros x dst R L S.
pose proof(Yu6 x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YeA x bs tx msg fence first _ wide R(fun p len O=>or_introl(Included p len(or_introl O))))L Gap)as Ix.
destruct(YlJ x bs tx msg fence first key(conj Al(conj Low(ex_intro _ wide(conj R(or_intror Address))))) (proj2(proj2 Ix)))as(T&B).
apply Yf2V.
destruct S as[Slot|Slot];[destruct T as(h&q&H& (_&Eq) &Live&_&Q)|destruct B as(h&q&H& (_&Eq) &Live&_&Q)];exists h,q;refine(conj H(conj _(conj Live Q)));congruence. }
destruct(YigH input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p len R=>or_introl(Included p len R))Arg Resolve(conj Both Cat)Links)as((Rt&Ct) &Lt).
exact(conj(conj(YeA mid bs tx msg fence first owns wide Rt(fun p len R=>or_introl R))Ct)Lt).
Qed.
End Qca8.
Module Qca9.
Import List.
Import Qb3.
Import ListNotations.
Import QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qbm QT QU Qb4X QcK QQ Qek Qb9P QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QaD QbNf QbNg Qb9N Qb9M Qas QZ Qca1 QcG Qat Qa0 Qcp Qfu QZn.
  Import QcZt Qrz QeO QRI QRs Qwr.
Section Marks.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Lemma YigJ(s t:state 64 F)key phase:mapped s ->G s ->Ydaz phase s tx key ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->G t.
Proof.
intros M R(hp&item&H&Slot&Row&Size&Phase)Arg Run.
pose proof(proj1(proj1 R))as(h&os&fs&wm&Ptr&Al&_&_&_&_&_&_&_&Ts&_).
pose proof(Ydo s hp h H Ptr)as ->.
destruct(Ymj s t 8 "addr" tx(Yo item)key(proj1 M)Ts Slot Arg Run)as(en&fin&ret&Dst&Key&Val&Entry&Ev&Exit).
destruct(cross s en Entry R)as(Live&Links).
assert(Mx:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(YJS phase s en tx key Entry(ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))as(h0&r&H0& (_&Eq) &Ready&_&K).
pose proof(proj1 Live)as(hw&_&_&_&P&A&_).
pose proof(Ydo en h0 hw H0 P)as ->.
assert(S:Yl en tx 8=Word(Yo item))by(rewrite(f_equal(fun z=>Yl z tx 8)Entry:Yl en tx 8=Yl s tx 8);exact(proj2 Slot)).
assert(Q:Yf2P en(Yo item)key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(Yf2M phase en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- refine(proj1(Yig4 en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key(n2w 1)ret owns Cover Mx Live _(Yfw2 en owns _ key Q)Dst Key Val Ev)).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact S]].
- exact(Yf2W en fin bs tx msg fence first owns false(Build_record_table 8 20 24 32) (Yo item)key(n2w 1)ret(proj1 Live)ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)S Mx Dst Key Val(or_introl Q)Ev).
Qed.
Lemma YigK(s t:state 64 F)key ret:mapped s ->G s ->Y1z s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M R(hp&item&H&Slot&Row&Size&Phase)Arg Run.
pose proof(proj1(proj1 R))as(h&os&fs&wm&Ptr&Al&_&_&_&_&_&_&Bs&_).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&v&actual&Entry&Exit&Bind&Dst&Key&Val&Ev).
unfold Ya in Bind,Arg;rewrite Arg in Bind;injection Bind as<-.
destruct(cross s en Entry R)as(Live&Links).
assert(Mx:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(YDU s en bs key Entry(ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))as(h0&r&H0& (_&Eq) &Ready&_&K).
pose proof(proj1 Live)as(hw&_&_&_&P&A&_).
pose proof(Ydo en h0 hw H0 P)as ->.
assert(S:Yl en bs 72=Word(Yo item))by(rewrite(f_equal(fun z=>Yl z bs 72)Entry:Yl en bs 72=Yl s bs 72);exact(proj2 Slot)).
assert(Q:Yf2P en(Yo item)key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(Yf2M true en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- exact(proj1(Yig4 en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key(n2w 1)v owns Cover Mx Live(or_introl S) (Yfw2 en owns _ key Q)Dst Key Val Ev)).
- exact(Yf2W en fin bs tx msg fence first owns true YaL(Yo item)key(n2w 1)v(proj1 Live)ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)S Mx Dst Key Val(or_introl Q)Ev).
Qed.
End Marks.
End Qca9.
Module Q0J.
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
Import Qjr QaD QEb QbZ Q00 QT QU Qan Qf8 QbF Qx7 Qai QJ QgY QcOu Qnu QY Qbh QaJ QaR QN QG Qby QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiEP s bs tx key ->Ya s(strlit "addr")key ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yet s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(Yp0 s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Ygo s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yak t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first O/\frozen O bs s t).
{ refine(YMw input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\ Y7 u bs tx msg fence first O/\frozen O bs s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycu u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya0 u v bs tx msg fence first E O A)(frozen_frame O bs s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(YuI u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key(YoZ s en tx 8 20 key Fr TxKey) (YoZ s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Q0J.
Module QcaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QkZ QaD QaB QiD QbIM QbX8 QbOC Qas QZ QT Q9Y QU QCk Qco Qaa Qap QaG QQ Qbu QYW Qbr Qab Qbv QkM Qbj QkB QaR QN Qau Qat Qc9 Qjf Qae QcU Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma YigL {F}(s t:state 64 F)ev r hp addr ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->w2n Yy<=w2n addr ->w2n addr+Yaw r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first owns ->forall b len x,owns b len ->YD b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
intros p len x Own Cell.
refine(eq_trans(f_equal(fun z=>memory z x)(eq_trans EndFrame Inner))_).
exact(proj1(proj2(Yfx8 en fin bs tx msg fence first r hp addr(n2w 1)rv owns BsR TxR MsgR Men(YhE s en bs tx msg fence first owns eq_refl Init) (or_introl S152) (Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall))p len x Own Cell).
Qed.
Lemma YigM {F}(s t:state 64 F)ev r hp addr c ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->w2n Yy<=w2n addr ->w2n addr+Yaw r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first owns ->forall b len x,owns b len ->YD b len x ->memory t x=memory s x.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)EndFrame)_).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(eq_trans(f_equal(fun z=>memory z x)Inner)_).
exact(YigL en fin ev r hp addr rv bs tx msg fence first owns Fr M Ev S168(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(YhE s en bs tx msg fence first owns eq_refl Init)p len x Own Cell).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;reflexivity.
Qed.
Lemma YigN {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(Yyb ck,s)=(None,t) ->forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\ forall p len x,owns p len ->YD p len x ->memory t x=memory s x.
Proof.
intros M Original Name C0 E owns Rt.
pose proof Original as(N&Ix&LF&LH);pose proof Name as Addr;pose proof C0 as C.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
{ destruct(QbX8.YgMZ s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Original Name C0 E owns Rt)as(more&Final&Sub).
exact(Yen t bs tx msg fence first more owns Sub Final). }
intros p len x Own Cell;refine(eq_trans(f_equal(fun z=>memory z x)Ft)_).
exact(YigM en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR(YhE s en bs tx msg fence first O eq_refl RO)p len x(or_introl Own)Cell).
Qed.
End QcaA.
Module QcaB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qfa QiD Qlu Q7y QXh QbIR QMm QbIM Qas Qgu QU Qkq QoG Qaw Qan Qaa Qap Qc0 Qah QrX Qf8 QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai Qct QJ Qec Qab Q0J QcaA QY QaR QN Qkc QG QMy QzD Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
  Section Prefix.
Context {F:Type}(origin:state 64 F)(bs tx msg fence first addr:word 64).
Definition read_watch(s:state 64 F):=memory s addr=memory origin addr/\ exists owns,Y7 s bs tx msg fence first owns/\QzD.tracked owns bs addr.
Lemma watch_forward s t:Yfz s t bs tx msg fence first ->memory t addr=memory s addr ->read_watch s ->read_watch t.
Proof.
intros Pass Eq(Prev&owns&R&Low&p&len&O&Cell).
destruct(Pass owns R)as(more&T&Incl);split;[exact(eq_trans Eq Prev)|].
exists more;split;[exact T|split;[exact Low|exists p,len;exact(conj(Incl p len O)Cell)]].
Qed.
Lemma watch_frame x y:Yj y=Yj x ->read_watch x ->read_watch y.
Proof.
intros E;apply watch_forward;[exact(YvD x x y bs tx msg fence first E ltac:(intros O R;exists O;auto))|].
exact(f_equal(fun z=>memory z addr)E).
Qed.
Lemma watch_operand x y:w2n addr+8<=scratchStart ->YlR x y ->read_watch x ->read_watch y.
Proof.
intros Lim Op;apply watch_forward.
- exact(YXI x x y bs tx msg fence first Op ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(proj2 Op))addr Lim).
Qed.
Lemma watch_stack stmt s t ev rec fuel r:w2n addr+8<=scratchStart ->Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->Ya9 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->read_watch s ->read_watch t.
Proof.
intros Lim Static M Fr St Run Flow;apply watch_forward.
- exact(YgMa stmt s s t ev rec fuel r bs tx msg fence first Static M Fr St Run Flow ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(Yt0 stmt s t ev rec fuel r Static M Fr St Run Flow))addr Lim).
Qed.
End Prefix.
Theorem history_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->let Rows:=read_watch h bs tx msg fence first addr in(ext=true ->forall en z v aa ak,reached QG.entry_call start(YCV ext)en ->lower<=clock z ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya9 z ev rec/\Rows z) ->Rows t.
Proof.
intros D start Shape Ct Ch Root Lim Init Bh Sponge U P Run Good Low Rows Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(watch_operand h bs tx msg fence first addr h t Lim Done Init)|apply(watch_frame h bs tx msg fence first addr l1 t F1)].
pose proof(watch_operand h bs tx msg fence first addr h u1 Lim Keep1 Init)as Rows1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(watch_frame h bs tx msg fence first addr l2 l1 F2).
pose proof(watch_operand h bs tx msg fence first addr u1 u2 Lim Keep2 Rows1)as Rows2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(watch_operand h bs tx msg fence first addr u2 l2 Lim Done Rows2)|apply(watch_frame h bs tx msg fence first addr l3 l2 F3)].
pose proof(watch_operand h bs tx msg fence first addr u2 u3 Lim Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(watch_stack h bs tx msg fence first addr chg u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(watch_stack h bs tx msg fence first addr chg u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "c")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Rows u5).
{ destruct Rows4 as(K&owns&R&Tr).
destruct(YigN u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(New&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)K). }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(watch_frame h bs tx msg fence first addr last l3 Ft).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Site.
assert(RowsE:Rows en)by exact(watch_frame h bs tx msg fence first addr u5 en eq_refl Rows5).
assert(HZ:Ya9 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site ltac:(lia)Ben Kaddr Body RowsE).
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(watch_forward h bs tx msg fence first addr en z _ _ RowsE).
exact(proj1(YgMW input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj1 Ien)) (proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr)).
destruct RowsE as(_&owns&R&Tr).
exact(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Body ltac:(lia)Sponge _(or_introl(or_intror(conj Hi Fit)))Kaddr(proj1(proj2(proj2(proj2 Ben))))owns R addr Tr). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(watch_stack h bs tx msg fence first addr T u6 last ev rec 3 r Lim Ct(path_mapped _ _ _ _ Ms Next)Fr(YiU z u6 ev rec eq_refl(proj1 HZ))Tail Lf(watch_frame h bs tx msg fence first addr z u6 eq_refl(proj2 HZ))).
Qed.
End QcaB.
Module QcaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO QaD Qio Qbf QaB QEu QT Q9Y QU Qbg QbIN Qeu Qbk QQJ Qul QQ QcZ Qax QYW Qac QbX Qaj Qac6 QkM Q7M QaJ QaR QN Qau Qaz QaT Qak Qa0 Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Theorem history_code_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\ forall ptr len a,owns ptr len ->w2n buf+64<=w2n a ->YD ptr len a ->memory t a=memory s a.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt Prefix).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(YR3 s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YR3 s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:Ygz en tx buf)by(apply(Yx2 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(Yff7 entry z bs tx msg fence first O(YhE en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Ygz entry tx buf)by(exact(Yx2 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdaG entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygz u tx buf)by(exact(Yx2 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Yf4J u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(YhE z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write)as(Imid&_&Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+exact(Yen t bs tx msg fence first O owns(fun b len I=>or_introl I) (YR3 mid t _ _ _ _ _ _ Imid All D B)).
+intros ptr len a Part High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a(or_introl Part)Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
right;unfold YD in Cell;lia.
Qed.
End QcaC.
Module QcaD.
Import List.
Import Qb3.
Import ListNotations.
Import Qau QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qbm QT QU Qb4X QcK QQ Qek Qb9P QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QaD QbNf QbNg Qb9N Qas QZ Qca1 QcG Qat Qae QbE Qa0 Qcp Qfu QcF QZn.
  Theorem YigO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop)spec: (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped s ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav s ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->Ycg(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav t) /\ forall b len a,owns b len ->Qau.YD b len a ->memory t a=memory s a.
Proof.
intros Sub M Reg Links Member Off Slot Query Tab K V Run.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(Yf2X s t bs tx msg fence first owns false spec dst key value ret(proj1 Reg)B T Links ltac:(discriminate)Member Slot M Tab K V(proj1 Query)(proj2 Query)Run)as Lt.
assert(Support:Yfw1 s owns dst key).
{ intros hp r P Addr Ready;right.
destruct(proj2 Reg)as(h&parts&records&zones&old&fresh&index&H&_&_&Tx&Group&Strong&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ybv s tx _ _ spec Tx Member)as(xs&q&ys&Eq& (_&Field) &Width&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Yba s h h r q Ready(proj1(proj1 Group q I)));congruence).
subst r;split;[apply Strong;[exact I|right;exists(record_offset spec);auto]|now rewrite Width]. }
destruct(Yig4 s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret owns Sub M Reg(or_intror(ex_intro _ spec(conj Member(conj Off Slot))))Support Tab K V Run)as(Rt&Keep).
exact(conj(conj Rt Lt)Keep).
Qed.
End QcaD.
Module QcaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab Qac QT QJ Qr5 Qaz Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qat Qa0 QZ Qa9 QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qauj Qas QeO.
Import alignment.
Import QcZp QcaD QcZt Qdv QcG Qcp.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Theorem YigP(s t:state 64 F)rv:let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->G s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->G t.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(Yifn u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_&_&_&E&_);pose proof(w2n_lt tx);lia).
destruct(YeBm s t key rv M Sk Fit Run)as[(Same&Dom&Byte)|(u&mid&At&K&Gl&D&B&Write&Mark&Final&Dom&Byte)].
- exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(Yifn s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h&os&fs&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ymj u mid 40 "k" tx(Yo q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(Bound:Yl en tx(record_offset spec)=Word(Yo q)).
{ change(Yl(Yj en)tx 40=Word(Yo q));rewrite Entry;exact(proj2 Slot). }
pose proof(Yift bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(YigO en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yo q)key(n2w 1)r owns spec Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done&_).
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Lookup.
End QcaE.
Module QcaF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QT QU QbIP Qan Qah QQ QbF Qac Qai QJ Qab QY QN QG Qaz Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qca3 QcaE QcZt Qdv QcG Qcp Qzq Qb3 QaD QdZ.
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Theorem YigQ input ctxt s0 k ex ef v lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg0 start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->G ef.
Proof.
intros D start(out&Init&Path)U P Time Nib Sp Pl Early Addr Hi Fit Run Gex.
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(Yig8 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ Path In))) (QY.reached_trans _ _ _ _ _ _ At In)Body ltac:(lia)Room Cover eq_refl Hi Fit(proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1 Ge2))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YigP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.
End Lookup.
End QcaF.
Module QcaG.
Import Qaj Qas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWb Qap QQ QJ QyE QoQ QN Qae.
Open Scope N_scope.
Import QkF QiM Qat.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qlj QcZv QcZt QcXJ Qas QcG Qae Qab.
Import QYe Qb5 QcZw QFo Qby QXi Qwr.
Import alignment.
  Lemma YigR(s x y:S):fresh_step s x ->fresh_step x y ->fresh_step s y.
Proof.
intros(h&mid& [H P A L B T D E W] &K&Sx) (q&top& [Q R Al U B1 T1 D1 E1 W1] &K1&Sy).
pose proof(Ydo x mid q P Q)as ->.
exists h,top;split.
- constructor;try assumption;try lia;try congruence.
intros a End;rewrite W1 by lia;exact(W a End).
- split;[intros k Ne;now rewrite K1,K|intros a Bound;now rewrite Sy,Sx].
Qed.
Lemma YigS(s x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->fresh_step s x ->fresh_step s y.
Proof.
intros G D E(h&top& [H P A L B T D0 E0 W] &K&Sx).
pose proof(f_equal fst G:memory y=memory x)as Mem.
pose proof(f_equal snd G:globals y=globals x)as Gl.
exists h,top;split.
- constructor;[exact H|unfold Yn;now rewrite Gl|exact A|exact L|now rewrite Gl|now rewrite Gl|congruence|congruence|intros;now rewrite Mem,W].
- split;[intros;now rewrite Gl,K|intros;now rewrite Mem,Sx].
Qed.
Section Quiet.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Lemma YigT(s:S):Reg s ->fresh_step s s.
Proof.
intros((R&_) &_).
pose proof(proj1 R)as(h&os&fs&wm&Ptr&Al&Max&_).
exists h,h;split;[constructor;auto;lia|auto].
Qed.
Lemma YigU(s t:S):owns packet bytes ->w2n msg+176<=w2n packet ->mapped s ->Reg s ->fresh_step s t ->Reg t.
Proof.
intros Owned Room M((R&Links) &C)(hp&top&Frame&Keys&_).
assert(A:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;discriminate).
assert(I:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;discriminate).
split.
- split.
+exact(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M R Owned Room Frame A I).
+exact(YtH s t bs tx msg fence first owns hp top(proj1 R)Frame Links).
- destruct Frame as[H T Al Bounds _ _ D B Keep].
pose proof(proj1 R)as(h&os&fs&wm&Ptr&_&_&_&Fit&Fm&Mf&Limit&_).
pose proof(Ydo s hp h H Ptr)as ->.
refine(YPz dir tx(w2n arr+128)sel s t M C _ D B A I _).
+intros q Q;rewrite(Ydo s hp q H Q);exists top;exact(conj T(proj1 Bounds)).
+intros b len _ _ End a(_&L);apply Keep;lia.
Qed.
End Quiet.
End QcaG.
Module QcaH.
Import alignment.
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
Import Qx1 QXi QHf Qas QT QU QDc QoG QaF Qap Qah QaE QaV QQX Qs4 QYc Qpf QKi QZp Qql QDV QQ QbF Qbu Qac Qai QJ Qec QgY Qab QX7 QlZ Q07 Q09 Qfb QoQ QY QN QG Qak.
Open Scope N_scope.
Import QkF QiM Qat QcaG QcZw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context(cacheTag:YfQ).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Context(sys:S)(lower:N)(ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Index:=(fun x=>YIq x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Definition YigV:=forall en z v,reached Yz sys ec en ->lower<=clock z ->Index en ->Layout en ->Reg en ->evaluate(ec,en)=(Some(panSem.Return v),z) ->Reg z.
Lemma YigW input ctxt s0 k ex ef v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys YjG ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->Index ex ->evaluate(YjG,ex)=(Some(panSem.Return v),ef) ->Layout ex ->Reg ex ->YigV ->Reg ef.
Proof.
intros D start Sys Visit U P Time Before After Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed Init Code.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Q:=fun y:S=>rjbL ex ev rec y/\exists z,mapped z/\ Reg z/\ fresh_step z y).
enough(Result:Q ef).
{ destruct Result as(_&z&Mz&Rz&Step).
exact(YigU bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z ef Owned Room Mz Rz Step). }
refine(Y6b ex ef v Q Mx Run _(fun x H=>proj2(proj2(proj1 H)))_ _).
- intros x y E Dom B(Bx&z&Mz&Rz&Step).
split;[exact(rjbL_data ex x y ev rec E Bx)|].
exists z;exact(conj Mz(conj Rz(YigS z x y E Dom B Step))).
- intros x y Step(Bx&z&Mz&Rz&Prior).
split;[exact(Yi42 x y ex ev rec Fe Gap Step Bx)|].
exists z;exact(conj Mz(conj Rz(YigR z x y Prior Step))).
- intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YjG ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi3y input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(YqP ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yek ex en _ _ eq_refl Idx)Order eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
+exact(conj W(conj Buf(YgAD input ctxt s0 k lower en z ec _ D U P Re Yi3z Yi40 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
+assert(Rz:Reg z).
{ refine(Code en z val(reached_trans _ _ _ _ _ _ Visit In)ltac:(lia)_(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)_ Body).
*exists target;exact(conj Sponge(conj Order(conj(conj(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (conj(Yj5 ex en _ _ eq_refl Cache)(Yek ex en _ _ eq_refl Idx))) (conj eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl))))).
*exact(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room ex en Mx ltac:(repeat split;reflexivity)Init). }
exists z;exact(conj(YI _ _ _ _ Body Mx)(conj Rz(YigT bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z Rz))).
Qed.
Lemma YigX input ctxt s0 k ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped sys ->YH ev ->w2n rec+104<=w2n ev ->YigV ->forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz sys p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->Reg x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Index(set_locals ls(dec_clock x)) ->Reg z.
Proof.
intros D start Site U P Before After Ms Fr Gap Code f args x p ls rt out z Kind Reach Bx Old Rx Enter Eval Good Lz Idx.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=Yi)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
pose proof(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room x en Men ltac:(repeat split;reflexivity)Rx)as Ren.
destruct Enter as(vs&_&Found&_).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Code en z rv Reach Lz Idx Len Ren Eval).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(Yip(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YigW input ctxt s0 k en z rv ev rec D Site Reach U P Lz Before After Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Idx Eval Len Ren Code).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Yi41 en z ex C Eval).
Qed.
End TrackCache.
End QcaH.
Module QcaI.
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
Import Qjr Qx1 QaD QiD QbYs Qc2K QbZ Qas QT QU QbIP Qan Qah QRI QRs Qf8 Qul QQ QbF Qba Qac Qai QJ Qec QgY Qab QcaB QcaC QY QaJ QaR QN QG Qaz Qak QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem history_lookup_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yet s bs tx key ->Ya s(strlit "addr")key ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O bs s t).
{ destruct(Ygo s bs tx key(proj2(proj2 Ix))Query)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
}
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
Theorem history_ext_lookup input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall origin addr,w2n(YE bs)+64<=w2n addr ->read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run origin addr Above Watch.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJS true ex en tx target eq_refl A)(YDU ex en bs target eq_refl B)). }
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhP1(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_lookup_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Key Kaddr(conj RMen(conj(Yj5 ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygz en2 tx(YE bs))by exact(Yj5 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya0 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
apply(watch_frame origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End QcaI.
Module QcaJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QT QU QbIP Qan Qah QRI QRs QQ QbF Qac Qai QJ Qab QY QN QG Qaz Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QcaE QcZt Qdv QcG Qcp Qzq Qb3 QaD QdZ QcaF QcaH QcZw QcaI QcXJ QiM QKi QaF Qae Qfb Qag Qev Qb5 Qcw Qat.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Definition YigY(start:S)lower:=forall en z v target,Yg0 start(Yh guestFn_get_account)en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->lower<=clock z ->Ya en(strlit "addr")target ->Ydaz true en tx target ->Y1z en bs target ->G en ->G z.
Lemma YigZ input ctxt s0 k ex ef v lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg0 start(Yh guestFn_ext_code_of)ex ->lower<=clock ef ->w2n(YE bs)+64<=w2n arr+128 ->Ya ex(strlit "addr")target ->Ydaz true ex tx target ->Y1z ex bs target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->YigY start lower ->G ef.
Proof.
intros D start(out&Init&Path)Time Early Addr TKey BKey Run Gex Getter.
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(Getter en z v1 target(ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ Path In)))Body ltac:(lia)eq_refl(YJS true ex en tx target eq_refl TKey) (YDU ex en bs target eq_refl BKey)Gen)as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1 Ge2))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YigP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.
Theorem Yiga input ctxt s0 k lower sys(sel:word 64->N->Prop)cacheTag workspace kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg0 start Yz sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 -> (forall p len,sel p len ->owns p len) ->YigY start lower ->YigV cacheTag bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel sys lower workspace kb X.
Proof.
intros D start(out&Init&Path)U P Nib Sp Pl Low Early Sub Getter ex ef v Reach Time(target&Sponge&Order& (RM&Cache&Idx) &Addr&Lookup)_(Reg&Covered)Run.
assert(Origin:Yg0 start(Yh guestFn_ext_code_of)ex)by(exists out;exact(conj Init(QY.reached_trans _ _ _ _ _ _ Path Reach))).
pose proof(QY.reached_trans _ _ _ _ _ _ Init(QY.reached_trans _ _ _ _ _ _ Path Reach))as At.
split.
- destruct Lookup as[(Hi&Fit)|(T&B)].
+exact(YigQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds input ctxt s0 k ex ef v lower target D Origin U P Time Nib Sp Pl Early Addr Hi Fit Run Reg).
+exact(YigZ input ctxt s0 k ex ef v lower target D Origin Time Early Addr T B Run Reg Getter).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)sel ex ef Mx Covered _ Dom Byte _ _ _).
+intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yie(Yh guestFn_ext_code_of)ex ef(w2n hp)_(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
+refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_ext_code_of,ex)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(Yh guestFn_ext_code_of,ex)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+intros p len O Above _ q Cell.
destruct Cell as(L&H).
refine(proj1(history_ext_lookup input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target D At U P Time Sponge RM Cache Idx Order Addr Lookup Run ex q ltac:(lia)_)).
split;[reflexivity|exists owns;split;[exact(proj1(proj1 Reg))|]].
split;[lia|exists p,len;exact(conj(Sub p len O)(conj L H))].
Qed.
End Lookup.
End QcaJ.
Module QcaK.
Import QaT QeK QgY.
Import HostMemory.
Import Qca0 Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qas QT QU Qb3 Qan Qah QQ Qac Qai QJ QcSN Q9K QcG QkY QY QN QG Qby QdZ Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qca9 QcZt QRs QRI Q1v QaJ Qnz QO5 QeO QaB Qkt Qab QbF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation tail:=(Yoe opt).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem Yigb input ctxt s0 k lower(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start opt s ->evaluate(opt,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya s(strlit "addr")key ->Ydaz true s tx key ->Y1z s bs key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Origin Run Time Addr Phase Block R.
pose proof Origin as(out&Init&Path).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root opt s)as Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
set(builder:=BuilderKeyBuffer buf)in*.
assert(Tables:Yak s bs pl rows n bo arr tx log builder msg fence first).
{ exact(YeA s bs tx msg fence first _ owns(proj1(proj1 R)) (fun b len W=>Cover b len(or_introl W))). }
pose proof Run as Whole.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
pose proof(YigJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover s u key true Ms R Phase Addr Mark)as Gu.
destruct(Ydb0 true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(Ydaw s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Tables Block(or_introl eq_refl)Ms Addr Mark)as BlockU.
assert(AtTail:reached opt s tail u).
{ exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Ms AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(cross u t Same Gu).
- apply(cross last t Exit).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YigJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover mark marked key false Mm(cross u mark Entry Gu)(YJS false u mark tx key Entry PhaseU)AddrM MarkM)as Gz.
pose proof(Ydaw mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Rm(YDU u mark bs key Entry BlockU) (or_introl eq_refl)Mm AddrM MarkM)as BlockZ.
pose proof(path_mapped _ _ _ _ Ms AtBlock)as Mz.
destruct(YqK _ _ marked last key value AtBlock(proj1 Mz) (YFZ mark marked key AddrM MarkM)Read)as[Frame|(m&z&before&done_&v&AtMark&E&K&Write&Next&_&Witness&Body&End)].
+exact(cross marked last Frame Gz).
+apply(cross done_ last End).
pose proof(YigK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover m z key v(path_mapped _ _ _ _ Ms AtMark) (cross marked m E Gz) (YDU marked m bs key E BlockZ)K Write)as Gm.
destruct(cross z before Next Gm)as(Reg&Links).
destruct(Y4J input ctxt s0 k _ s _ before pl D Origin Witness Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root Witness)as At.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Witness Whole Body))as Cut.
split.
*exact(account_witness_mode false _ input ctxt s0 k before done_ lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib value owns(or_introl eq_refl)Prefix D At Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Body Cut).
*exact(YiMb _ input ctxt s0 k before done_ lower bs tx msg fence first nib value owns(or_introl eq_refl)Prefix D At Bound ltac:(lia)U P(proj1 Reg)Body Cut Links).
Qed.
End Lookup.
End QcaK.
Module QcaL.
Import Qca8 QfZ QbZ Qdl Qaz QaT.
Import HostMemory.
Import Qca0 Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas QT QU Qb3 Qan Qah QQ Qac Qai QJ Q9K QcG QkY QY QN QG Qby QdZ Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qca9 QcZt QbZ QeO QaB Qab QbF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation tail:=(Yoe opt).
Import QcaJ QcaK Qu2 Qda Qfv Qbt Qjr Qic QbC Qaw QxE QFo.
Import extra.
Import finite_map.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem Yigc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->w2n(YE bs)+59<=w2n tx ->forall s t ret key,Yg0 start(Yh guestFn_get_account)s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya s(strlit "addr")key ->Ycp bs tx msg fence first s key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room Gap s t ret key(out&Init&Path)Run Time Addr Key R.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite YxI in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Tm:G mid).
{ pose proof(cross s en eq_refl R)as Re.
refine(YigI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid value key D U P Nib Sp Pl Floor Arr _(reached_trans _ _ _ _ _ _ Root Read)Get _ Room Cover Gap _ _(proj1 Re)(proj2 Re)).
- exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm.
- destruct Key as[K|K];[now left|right].
exact(Yca s en bs tx msg fence first key(Ya0 s en _ _ _ _ _ eq_refl)K). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(YaG empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(cross u t(eq_trans Frame(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&wm&Ptr&Align&High&L1&L2&L3&L4&L5&_).
destruct(QxE.returning_empty_account_heap_frame start b u hp Map(Qaw.Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia)Empty)as(next&Alloc&Keys).
split.
- refine(YhJ b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next(path_mapped _ _ _ _ Ms At)Reg(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Alloc _ _);apply Keys;cbn;tauto.
- exact(YtH b u bs tx msg fence first owns hp next(proj1 Reg)Alloc Links).
Qed.
End Lookup.
End QcaL.
Module QcaM.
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
Import Qvv Qbfw QeA Qas Qma QcLf QcLe QC1 QcLn Qan QaF QbF Qac Qai QJ QcTo QcU0 QlZ Qfb QY QN QG Qaz QeO QaD QaB QfZ QbZ QZn QZ QT QU QQ Qab Qaj QkM Qau Qc5 Qat QaT Qae QbE Qa0 QcU QaA.
Import QcZo ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep QaE QaR.
Local Opaque evaluate guestAst Yi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yep 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem history_created_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->forall X:word 64->N->Prop,Y7 s bs tx msg fence first X ->forall ptr len a,X ptr len ->YD ptr len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaG created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Yqg in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybv s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yo stored=Yo row)by(pose proof(proj2 Slot)as Stored;change(Yl s tx 56=panSem.Word(Yo stored))in Stored;change(Yl s tx 56=panSem.Word(Yo row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ymj s mid 56 "addr" tx(Yo row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yl en tx 56=panSem.Word(Yo row))by(change(Yl(Yj en)tx 56=panSem.Word(Yo row));rewrite Entry;exact Cell).
pose proof(Yd0 s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(Yh6 s en hp row(f_equal(@memory 64 F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgUf en bs tx msg fence first addr created_row hp row(Yca s en bs tx msg fence first addr(Ya0 s en _ _ _ _ _ Entry)Safe)Member eq_refl Ce Pe(proj1 RowE))as Query.
intros X RX ptr0 len0 a Part InA.
pose proof(Ya0 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf1P en(Yo row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf1S en fin bs tx msg fence first created_row(Yo row)addr(n2w 1)value O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(_&W&_).
change(memory(Yj mid)a=memory(Yj s)a).
rewrite Exit,<-Entry.
exact(W ptr0 len0 a(or_intror Part)InA).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_creation_prelude(X:word 64->N->Prop)base len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yf5 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(Yf5,s)=(None,z) ->Y7 s bs tx msg fence first X ->X base len ->YD base len watch ->w2n log+YP<=w2n base ->w2n(YE bs)+64<=w2n base ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->memory z watch=memory s watch.
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre RX Reg W JL BL WL WH.
destruct(YM0 input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
destruct(Yi4r s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ym7 s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi4K input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(Ym7 b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YQX c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ym7 v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(Ya0 s a _ _ _ _ _ A X RX)as RA.
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd).
destruct(YM0 input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)as(Order&Buf&_&_&Cap).
destruct Ta as(Live&Ix&Fields&Links).
destruct(proj2(history_covered_destroy_storage a b bs pl rows n bo arr tx log builder msg fence first ret Ma Live Ix Fields Links Order Buf Before After Ja Cap Del)X RA)as(RB&Saved).
pose proof(Ya0 b c _ _ _ _ _ B X RB)as RC.
pose proof(Ya0 v e _ _ _ _ _ E X(Keep X RC))as RE.
rewrite(f_equal memory F:memory z=memory f).
rewrite(history_nonce_word X base len watch input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia)RE Reg W JL BL WL WH).
rewrite(f_equal memory E:memory e=memory v).
rewrite(history_created_mark c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark X RC base len watch Reg W).
rewrite(f_equal memory B:memory c=memory b),(Saved base len Reg(conj JL BL)watch W).
now rewrite(f_equal memory A:memory a=memory s).
Qed.
End QcaM.
Module QcaN.
Import Qab Qae QaF QcZo QcZw QcXJ Qau Qag Qcw Qev Qc5.
Import HostMemory.
Import QcZz Qaz QmG Q3d QbZ QkM Qdl Qzq.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaD Qas QT QU Qdv QcHE Qb3 Qan Qah QQ Qac Qai Qek QJ QFo QcHc QcG QkY QcHF QY QN QG QFq QbMu Q1B QdZ Qcp.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.
Import QcZt QcaL QaR QbfU QTg QfZ QbF Qb5.
Local Abbreviation increment:=(Yh guestFn_increment_nonce).
  Theorem Yigd input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start increment en ->reached QG.entry_call start increment en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "addr")key ->Ycp bs tx msg fence first en key ->YbC en log ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->reg t/\Yav t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor(out&Init&Path)Root Room Sub Arg Key Names Geo GapKey Reg Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Extend:exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\ Y7 en bs tx msg fence first wide/\ (Ycg 20 wide key \/Ycv bs key)).
{ destruct Key as[Sep|(Al&Low&X&RX&Address)].
- exists owns;exact(conj(fun _ _ H=>H)(conj(proj1 Reg)(or_intror Sep))).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yi6 en bs tx msg fence first owns X(proj1 Reg)RX)as Both.
exists wide;exact(conj(fun _ _ H=>or_introl H)(conj Both(or_introl(YigA en bs tx msg fence first key wide Both(or_intror Address)Al)))). }
destruct Extend as(wide&Incl&Both&Query).
assert(Cover:forall b len,base b len ->wide b len)by(intros;apply Incl;now apply Sub).
set(G:=fun x:state 64 HostMemory.HostMemory=>YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yav x).
assert(Ge:G en)by exact(conj(conj Both(proj2 Reg))Links).
assert(Read:forall g z v,reached increment en getter g ->Yj g=Yj en ->Ya g(strlit "addr")key ->evaluate(getter,g)=(Some(panSem.Return v),z) ->G z).
{ intros g z v At E Addr Get.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Time.
refine(Yigc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide Cover input ctxt s0 k lower D U P Nib Sponge Bl Floor Arr Room GapKey g z v key(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path At)))Get ltac:(lia)Addr _(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en g E Ge)).
destruct Key as[Sep|Created];[now left|right].
exact(Yca en g _ _ _ _ _ _(Ya0 en g _ _ _ _ _ E)Created). }
unshelve epose proof(YggU en t ret key Me Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Addr Get.
destruct(proj1(proj1(Read g z val V E Addr Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Rz&Lz).
pose proof(YI _ _ _ _ Get(path_mapped _ _ _ _ Me Visit))as Mz.
destruct Fresh as[H T Al Span Keys Dom Byte Keep High].
assert(Gu:G u).
{ split;[|exact(YtH z u bs tx msg fence first wide hp top(proj1 Rz)Frame Lz)].
refine(YhJ z u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mz Rz(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Frame _ _);apply Keys;discriminate. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
pose proof(Yl8 increment en _ u log(proj1 Me)ltac:(split;vm_compute;reflexivity)At Names)as J.
pose proof(Yig2 input ctxt s0 k u last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key v D(reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At)A Query Cover Room J Geo(proj1 Gu)Body ltac:(lia) (proj2 Gu))as Final.
destruct(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last t End Final)as((Tables&Cat) &L).
exact(conj(conj(Yen t bs tx msg fence first wide owns Incl Tables)Cat)L).
Qed.
Theorem covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key d(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start Yz d ->reached Yz d increment en ->Ybu en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "addr")key ->Ycp bs tx msg fence first en key ->YbC en log ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->let Q:=YGd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns sel in Q en ->Q t.
Proof.
intros D start base U P Nib Sponge Bl Arr Floor(out&Init&Path)Visit Ix Sub Room Cover Arg Key Names Geo Gap Run Time Q(Reg&Covered).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split.
- exact(Yigd input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key D U P Nib Sponge Bl Arr Floor(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Visit)))At Room Cover Arg Key Names Geo ltac:(destruct Geo as(BL&LB&BA&AT&AF);lia) (proj1 Reg)Run Time(proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
refine(YPz dir tx(w2n arr+128)sel en t Ms Covered _ DomT ByteT _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Hptr&_&Max&_).
unfold Yn in Hptr,H0;rewrite Hptr in H0;injection H0 as<-.
destruct(Yie(Yh guestFn_increment_nonce)en t(w2n hp)_(proj1 Ms)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp&Hnew&Span).
exists newhp;exact(conj Hnew(proj1 Span)).
*refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_increment_nonce,en)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*refine(Yao(Yag false)Yht _(Yh guestFn_increment_nonce,en)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*intros b0 len Own High End watch Cell.
destruct Geo as(BL&LB&BA&AT&AF).
pose proof(proj1(proj1 Reg))as(_&_&_&_&_&_&_&_&TxFence&FenceMsg&_).
refine(history_nonce_word owns b0 len watch input ctxt s0 k d en t key lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret D Root Visit U P Ms Ix Arg Key(proj1 Names)ltac:(lia)Run Time(proj1(proj1 Reg)) (Sub b0 len Own)Cell _ _ _ _);unfold YD in Cell;lia.
Qed.
End QcaN.
Module Q48.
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
Import alignment.
Import panLang.
Import QaD Qio QfL QfK Qas QZ QT QUm Qdv Qb3 Qeu Qaa QQ QZ9 Qac QaU Qab QFo Q41 QAq Q47 QcG Q4S QkS QZ2 Qau Qaz QaT Qae Qby Qa0 QFq Qcp.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yige {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in let key:=YE bs in mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbW bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->reg t/\Yav t.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qio.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply Yk3;lia).
set(P:=fun s:state 64 F=>reg s/\Yav s/\Yl s tx 32=Yl en tx 32).
enough(Result:P t)by exact(conj(proj1 Result)(proj1(proj2 Result))).
refine(Yhom en t P ret Map Run _ _ _(conj Init(conj Links eq_refl))).
- intros s z E(R&W&Cell);split;[exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Ycc s z E W)|change(Yl(Yj z)tx 32=Yl en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(YtH s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yl;rewrite Mem;exact Cell].
- intros b u v value Kind At Eval(R&W&Cell).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym2 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+destruct(Yhoq en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(YiYu en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
unfold Yl;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YD;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YjU u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yhop u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yn v hp)by(unfold Yn;now rewrite G).
refine(YN7 u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
unfold Yl;rewrite Cells;[exact Cell|right;lia].
+destruct(YZP en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yl u tx 32=Word tab)by(now rewrite Cell).
assert(Names:YbC u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YiYt u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
unfold Yl;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YD;lia|lia].
Qed.
End Q48.
Module QcaO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import QeO QaD QfL Qbt QaB Qas QZ QT QU QQp Qb4X Qb3 QQ Qzh QbRY Qkm Qab Qaj Qb9P QcG QkS QkM QaR QN Qat QaT QbE Qa0 QaA Qcp.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem Yigf {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yepv s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yav s ->Yav t.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybv s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(Yep 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(Yep 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply Yqg in Tail;subst t.
destruct(Ymj s mid 56 "addr" tx(Yo stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Cell:Yl en tx 56=Word(Yo stored)).
{ change(Yl(Yj en)tx 56=Word(Yo stored));rewrite Entry;exact(proj2 Slot). }
intro Links.
assert(G:Y7 en bs tx msg fence first wide).
{ exact(proj1(YgR s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(L:Yav en)by exact(Ycc s en Entry Links).
apply(Ycc fin(empty_locals mid)Exit).
exact(Yf2X en fin bs tx msg fence first wide false spec(Yo stored)key(n2w 1)value G ltac:(left;apply Base;left;left;left;left;auto)ltac:(left;apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Cell Me Dst K V(proj1 Query)(proj2 Query)E).
Qed.
Theorem Yigg {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yho3 en bs tx msg fence first owns ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yl en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->Yav s ->Yav t.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(Yho7 en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yl in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y8p s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(YgR s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:Y7 call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YHm s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:Yepv call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(Yen call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
intro Links.
apply(Ycc fin(set_locals(locals s)fin)eq_refl).
exact(Yigf call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute(Ycc s call eq_refl Links)).
Qed.
End QcaO.
Module QcaP.
Import Qab Qae QaF QcZo QcZw QcXJ Qau Qag Qev Qc5.
Import HostMemory.
Import Qaz QZ Q3d QbZ Qdl Qzq.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaD Qas QT QU Qdv QcHE Qb3 Qan QQ Qac Qai QJ QcHc QcG QkY QcHF QY QN QG QFq QbMu Q1B QdZ.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.
Import QcZt QcaL QbfU QTg QfZ QbF Qb5.
Local Abbreviation increment:=(Yh guestFn_increment_nonce).
Import Qvv Qbfw QeA Qas Qma QcLf QcLe QC1 QcLn Qan QaF QbF Qac Qai QJ QcTo QcU0 QlZ Qfb QY QN QG Qaz QaD QfZ QbZ QZ QT QU QQ Qab Qau Qc5 Qat QaT Qae.
Import QcZo ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep.
Local Opaque evaluate guestAst Yi.
Import QcaM QcaN Q48 QcaO QcH7 Qb4X Qme.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yigh bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(sel:word 64->N->Prop)m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->Yg0 start Yz d ->reached Yz d Yf5 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->(forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(Yf5,s)=(None,z) ->let Q:=YGd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns sel in Q s ->Q z.
Proof.
intros D start builder base U P Nib Sponge Bl Arr(out&Init&Path)Rd DRun Cut M T J Geo Gap Sub Room Cover Cm Cell K Kind Sp Pre Q(Reg&Covered).
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof Geo as(BL&LB&BA&AT&AF).
split.
- destruct(Yi4r s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ym7 s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi4K input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(Ym7 b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YQX c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ym7 v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd).
destruct(YM0 input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)as(_&Buf&_&_&Cap).
pose proof(@Yvf HostMemory.HostMemory bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns)as Frame.
pose proof(Frame s a A Reg)as Ga.
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra DRun Del)as TimeA.
pose proof(Yige a b lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret Ma Cover Room(conj Ja Cap)Geo Buf ltac:(lia) (proj1 Ga)Del ltac:(lia) (proj2 Ga))as Gb.
pose proof(Frame b c B Gb)as Gc.
assert(Key:Yepv c bs tx msg fence first owns).
{ destruct Kc as(Al&_&X&RX&Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yi6 c bs tx msg fence first owns X(proj1(proj1 Gc))RX)as Both.
exists ca,X;exact(conj Addr(conj Both(YigA c bs tx msg fence first ca wide Both(or_intror Address)Al))). }
pose proof(proj1(proj2(YhoN c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv Cover Mc(proj1 Gc)Key Mark)))as Rv.
pose proof(Yigf c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv Cover Mc(proj1 Gc)Key Mark(proj2 Gc))as Lv.
pose proof(Frame v e E(conj Rv Lv))as Ge.
destruct(YM0 input ctxt s0 k d _ e bs pl rows n bo arr tx log builder msg fence first D Root Re(proj1 Te)Je)as(_&_&_&_&CapE).
apply(Frame f z F).
exact(Yigd input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns e f r ca D U P Nib Sponge Bl Arr ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Re))) (reached_trans _ _ _ _ _ _ Root Re)Room Cover Arg(or_intror Ke) (conj Je CapE)Geo ltac:(lia) (proj1 Ge)Inc ltac:(lia) (proj2 Ge)).
- destruct(evaluate_invariants _ _ _ _ Pre)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)sel s z M Covered _ Dom Byte _ _ _).
+intros h H.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YGM Yf5 s z(w2n hp)_(proj1 M)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Pre Logic.I)as(top&Pt&Span).
exists top;exact(conj Pt(proj1 Span)).
+refine(Yao(strlit "bal_accounts")Yht _(Yf5,s)(proj1 M)_ _ _ Pre);vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(Yf5,s)(proj1 M)_ _ _ Pre);vm_compute;reflexivity.
+intros b len Own High End watch W.
pose proof(proj1(proj1 Reg))as(_&_&_&_&_&_&_&_&TxFence&FenceMsg&_).
refine(history_creation_prelude owns b len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z D U P Root Rd DRun Cut M T J ltac:(lia)Cm Cell K Kind Sp Pre(proj1(proj1 Reg)) (Sub b len Own)W _ _ _ _);unfold YD in W;lia.
Qed.
End QcaP.
Module QcaQ.
Import Qan QaD Qb3 QcaP QcZw QkD QcZt Qdv Qzq QdZ Qra.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qvv QeA Qas QZ QU QC1 QcLv QwB QaF Qap Qah QQ QcOl Qac Qai QJ Qab QGL QcRP QcRQ Qy3 Q1j QcW9 QcOm QlZ Qzi Qfb Qsv QY QN QG Qaz.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yigi sel ws kb input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex cell dir floor packet stop owns(chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->Yg0 start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Yu0 w msg ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->let Q:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Q w ->Q last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo Gap Sub Room Cover((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run Q(Reg&Covered).
destruct Under as(out&Init&Route).
pose proof(reached_trans _ _ _ _ _ _ Init Route)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YRP w bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi5E w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi5F msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(Ym7 w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yl s m 32=panSem.Word ca)by(unfold Yl;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&ByteLast&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite ByteLast,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
assert(Qs:Q s)by exact(conj(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg) (Yo8 _ _ _ _ w s Frame Covered)).
pose proof(Yigh bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z D U P Nib Sponge Bl Arr(ex_intro _ out(conj Init Route))Path Body Cut Ms Ts Js Geo Gap Sub Room Cover Cms CellS Ks Kind Sps Pre Qs)as Qz.
refine(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen(Cover _ _(or_intror(conj eq_refl eq_refl)))Room z last(YI _ _ _ _ Pre Ms)Dom Byte _ Older Qz).
intros name _;now rewrite(f_equal snd Data:globals last=globals z).
Qed.
End TrackCache.
End QcaQ.
Module QcaR.
Import QcZt QcZw QkD Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT Qag QgH Qh6 Qcu Qaa QbQ Qap QaG QbP QaV QQ QdI QJ Qab QlZ Qfb Qsv QoQ QtD QN QbB4 Qk1 QA9.
Open Scope N_scope.
Import QkF QiM Qat.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Start.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Step:=(YGd bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Lemma Yigj(x y:S):Yj y=Yj x ->Step x ->Step y.
Proof.
intros Eq(G&Reads);split.
- exact(Yvf bs pl rows n bo arr tx log buf cell dir lo msg fence first packet stop owns x y Eq G).
- exact(Yo8 _ _ _ _ x y Eq Reads).
Qed.
Lemma Yigk(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YW9 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(Yigj z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yvn st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
apply(Yigj u before Res).
exact(Yifx bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room st u Mst D Byte Keys(fun a Bound=>Words a ltac:(lia)) (Yigj z st Hst(Keep en z _ Site Entry B eq_refl))). }
destruct Pre as(R&Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLE _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(Yigj last t End).
refine(Yify bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room before last _(conj G(conj D(conj Byte Low)))Prev).
change(mapped(Yj before)).
destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- rewrite S0;exact(YI _ _ _ _ B Men).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
rewrite Res;apply(YI _ _ _ _ Hand).
change(mapped(Yj handler));rewrite S0;exact(YI _ _ _ _ B Men).
Qed.
End Start.
End QcaR.
Module QcaS.
Import Qb5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN QeR QQ Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qa9 QaT.
Import QcXL QcSS QazI QcG QbOs QcXM QcXJ Qlb QcZw Qas QaD Qwr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yigl(s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first(owns:word 64->N->Prop)packet bytes hp top sel:mapped s ->(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs<=w2n arr+128 ->Yn s hp ->YGd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YGd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel t.
Proof.
intros M Sub Floor Ptr0(((Runtime&Cat) &Links) &C0)End Al Grow Keys Dom Byte Mem.
destruct Runtime as(h0&old&fresh&warm&Layout).
pose proof(Ydo s hp h0 Ptr0(proj1 Layout))as ->.
change(YIA s bs tx msg fence first hp old fresh warm owns)in Layout.
assert(Lay:Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ destruct Layout as(P&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(Sub b k O)P0)]. }
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a(YKF s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C) (YuH s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
assert(Low:forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a).
{ pose proof Layout as(_&_&_&_&TF&FM&Top&FH&_);intros;apply Mem;lia. }
pose proof C0 as(h&parts&records&zones&ix&Ptr&Frozen&Span).
pose proof Layout as(H&_&_&_&Fit&_&_&_&Bs&Ts&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Cold:forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split;[split;[split|]|].
- refine(YiZd s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
- refine(YiZc s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
*cbn;tauto.
*cbn;tauto.
*intros b len P a C;pose proof(Span b len P)as(_&L&Hi).
unfold YD in C;apply Low;lia.
- exact(YiMz s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
- refine(YPz dir tx(w2n arr+128)sel s t M C0 _ Dom Byte(Keys _ _) (Keys _ _)_).
+intros h0 P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;exists top;exact(conj End(proj1 Grow)).
+cbn;tauto.
+cbn;tauto.
+intros base len Own High Hi watch Cell;apply Low;unfold YD in Cell;lia.
Qed.
End QcaS.
Module QcaT.
Import QcaS QcZw Qhr Qev Qb5 QcG QaD Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbfL Qxd QDs QbnU Qas Qci Qag Qca Qaw QcK Qan Qap QaG Qah Qce QhB QQ Qf5 QXv QdI Qaf Qaq QJ QbK Qfb QoQ QY QN QG Qj9 Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbXb QbXd Qxd QbfG QDs QbfI Qas QT Qag Qca QcK Qil Qaa Qap QiK QaG Qah QQ Qac QjF QdI Qaf Qaq QJ QbK Qfb Qsv QoQ QY QN QG Qj9.
Open Scope N_scope.
Import QkF QiM Qat.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Section Effects.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YGd bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Lemma Yigm input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->Yhy x child floor ->Reg x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Reg y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgNP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Below.
refine(Y1s input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
refine(Yigl x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp top sel Mx Sub Low Ptr Init Stop Align Span _ Dom Byte Keep).
- intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yh guestFn_emit_transfer_log,x) (proj1 Mx)Em _ _ Run));apply All;cbn;tauto.
+refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
Qed.
Lemma Yign input ctxt s0 k(p:S)child ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->w2n YG<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->forall site args,YJ site(strlit "run_precompile")args ->YcR prologue p Reg site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Front Le World site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Range:YgZ en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yaa _ _ _ D)as Base.
assert(Pure:Yg8 Yia=true)by(vm_compute;reflexivity).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base) (Yia,en)Hit Pure _ _ Run(Y3f r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(W:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)prologue p _ _ Cp eq_refl Visit));exact World. }
refine(Yigl x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp stop sel(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)Sub Low Ptr Init End Align Span _ Dom Byte _).
2:{ intros a Above Below;exact(Ygy4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim ltac:(lia)Below Run Flow). }
- intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yia,en)C B _ _ Run));apply All;cbn;tauto.
+refine(Yao(strlit "bal_accounts")Yht _(Yia,en)C _ _ _ Run);vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(Yia,en)C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Effects.
End QcaT.
Module QcaU.
Import Qra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import Qoa QCm QEF QL7 QZ QT Qb1 Qap Qcf QbD QaE QaV Qfp Qbo Qql QQ QjM Qbu Qac Qaq QJ Qab QlZ QcVx Qfb Qsv QlI QN QG Qkh Qar Qa7.
Open Scope N_scope.
Import QkF QiM Qat QyE QMm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
  Section Registered.
Context(cacheTag:YfQ)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context(G:S->Prop)(Keep:forall x y,mapped x ->YlR x y ->G x ->G y).
Local Abbreviation Q:=(YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\Yp3 h x ev).
Definition Yigo(x:S):=exists y,mapped y/\YlR y x/\G y.
Lemma Yigp x:mapped x ->G x ->Yigo x.
Proof. intros M H;exists x;refine(conj M(conj _ H));repeat split;reflexivity. Qed.
Lemma Yigq x:Yigo x ->G x.
Proof. intros(y&M&O&H);exact(Keep y x M O H). Qed.
Lemma Yigr x z:YlR x z ->Yigo x ->Yigo z.
Proof.
intros(A&B&C&D)(y&M& (E&F&J&W) &H).
exists y;refine(conj M(conj _ H)).
split;[now rewrite A|split;[now rewrite B|split;[now rewrite C|]]].
intros q L;now rewrite D,W.
Qed.
Lemma Yigs f0 pre r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->YZ h ->Layout h ->G h -> (forall site f args,Ydz Yh4 f=true ->YJ site f args ->forall x p ls rt rv z,reached(Ydu(Yh f0))h site x ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->Q z/\G z) ->evaluate(Ydu(Yh f0),h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\Layout pre/\G pre/\Yl pre ev 88=Yl h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(YiVj h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\Yigo x).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(YtI cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(Yigr x y Heap Snap). }
assert(Inv:((Ylt h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\YZ pre) /\ record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec) (Yigq _ Snap)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(YI _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(Yigp z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yigp h M Init)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj(Yigq _ Snap)Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End QcaU.
Module QcaV.
Import QcaT QcaU QcaS QcZw QcG QaD Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbfL Qxd QDs Qas Qag Qca QcK Qan Qap QaG Qah QQ QdI Qaf Qaq QJ Qfb QoQ QY QN QG Qj9 Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QCi Qxd QbfG QDs QbfI Qas Qgu QT Qag Qca QcK Qil Qap QiK QaG Qah QaV QQ Qac QdF QjF QAP QdI QbCI Qaf Qaq QJ Qaj Qfb Qsv QoQ Q0S QY QN QG Qj9.
Open Scope N_scope.
Import QkF QiM Qat.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Section Effects.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YGd bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma Yigt input ctxt s0 k(p z:S)child floor lower r ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->Yhy p child floor -> (forall w,w2n floor<w2n w ->YxS p w) ->w2n YG<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->Reg p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Reg t) ->Reg z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Front Le World Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:Yeo YIC prologue=true)by(vm_compute;reflexivity).
set(Tracked:=Yigo Reg).
assert(Data:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(Yigr Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(Yigq Reg(Yify bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room))as Force.
refine(Force z(YvW prologue p Tracked Data YIC _ Mp _ Check p r z(reached_root _ _)(Yigp Reg p Mp Init)Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(Yigp Reg y(YI _ _ _ _ Body Mx)_).
destruct(Y5T f Name)as[->|[->| ->]].
- exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Yign bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low input ctxt s0 k p child ws D Root Ev Fr Front Le World site args Here x b ls rt v y At(Force x Prev)Enter Body Good).
- assert(F:Yhy x child floor).
{ apply(YuF p x child floor Fr Fresh).
intros w Later.
refine(YZn input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(Yigm bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F(Force(set_locals ls(dec_clock x)) (Data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body).
Qed.
End Effects.
End QcaV.
Module QcaW.
Import QcZz Qca3 Qca4 QeK Qaz QmG Q3d QbZ QkM Qdl Qzq.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaD Qas QT QU Qdv QcHE Qb3 Qan Qah QQ Qac Qai Qek QbO QJ Q0o Q08 QFo QcHc QcG QkY QcHF QY QN QG QFq QbMu Q1B QdZ Qcp.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.
Theorem Yigu input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->(Ycg 20 owns sender \/Ycv bs sender) ->(Ycg 20 owns recipient \/Ycv bs recipient) ->YbC en log ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->reg t/\Yav t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo GapKey Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym2 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->YbC u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto).
refine((fun result=>conj(proj1 result)(proj1(proj2 result))) (YhpY en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _(fun _=>False)Yav lower ret _ Me Links Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun _ E=>False_rect _ E)_ Run Cut)).
- intros x z h top _ R Frame Upper W.
exact(YtH x z bs tx msg fence first owns h top(proj1 R)Frame W).
- intros b u v value[->| ->]At Body Time Reg Held.
+assert(O:Yg0 start getter u).
{ destruct Origin as(o&V&Earlier);exists o;exact(conj V(reached_trans _ _ _ _ _ _ Earlier At)). }
assert(Key:exists key,Ya u(strlit "addr")key/\(Ycg 20 owns key \/Ycv bs key)).
{ destruct(YLI en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
assert(End:reg v/\Yav v).
{ destruct Operand as[Query|Sep].
- exact(YiMe _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub(ex_intro _ key(conj Addr Query)) (YiMf _(or_intror(or_introl eq_refl))u lower bs tx msg fence first owns key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Addr Query)Reg Held).
- refine(Yig7 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub Addr _ Reg Held).
intros call dst Rc Lc Slot.
exact(Yig9 call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key(YeA call bs tx msg fence first _ owns Rc(fun p len H=>Sub p len(or_introl H)))Lc GapKey Slot Sep). }
exact(conj(proj1 End)(conj(proj2 End)(fun _ E=>False_rect _ E))).
+assert(Key:exists key,Ya u(strlit "addr")key/\(Ycg 20 owns key \/Ycv bs key)).
{ destruct(YId en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
destruct(Yig2 input ctxt s0 k u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value D(reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At)Addr Operand Sub Room(J _ u At)Geo Reg Body Time Held)as(End&L).
exact(conj End(conj L(fun _ E=>False_rect _ E))).
Qed.
Lemma Yigv input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->(Ycg 20 owns recipient \/Ycv bs recipient) ->YbC en log ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->reg t/\Yav t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QS as[Sep|(Al&Low&X&RX&Address)].
- exact(Yigu input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient(or_intror Sep)QR Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yi6 en bs tx msg fence first owns X(proj1 Init)RX)as Both.
pose proof(YigA en bs tx msg fence first sender wide Both(or_intror Address)Al)as Query.
assert(Other:Ycg 20 wide recipient \/Ycv bs recipient).
{ destruct QR as[(Fit&Read)|Sep];[left|now right].
split;[exact Fit|intros a W;destruct(Read a W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct(Yigu input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room(fun p len H=>or_introl(Sub p len H))Sender Recipient(or_introl Query)Other Names Geo Gap(conj Both(proj2 Init))Run Cut Links)as((Tables&Cat) &L).
exact(conj(conj(Yen t bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)L).
Qed.
Theorem Yigw input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycp bs tx msg fence first en recipient ->YbC en log ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->reg t/\Yav t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QR as[Sep|(Al&Low&X&RX&Address)].
- exact(Yigv input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS(or_intror Sep)Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yi6 en bs tx msg fence first owns X(proj1 Init)RX)as Both.
pose proof(YigA en bs tx msg fence first recipient wide Both(or_intror Address)Al)as Query.
destruct(Yigv input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room(fun p len H=>or_introl(Sub p len H))Sender Recipient QS(or_introl Query)Names Geo Gap(conj Both(proj2 Init))Run Cut Links)as((Tables&Cat) &L).
exact(conj(conj(Yen t bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)L).
Qed.
Theorem Yigx input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start move en ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->YbC en log ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->reg t/\Yav t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
exact(Yigw input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS(or_introl QR)Names Geo Gap Init Run Cut Links).
Qed.
End QcaW.
Module QcaX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QfZ QQ0 Qbg4 QD8 QbZ QT QDz QU QcK Qwr Qan Qah Qtt QmG QaE QQ QbF Qba Qf2 QbN4 Qac Qai QdF Qaf QJ QY QN Qau Qc5 QG Qaz Qbz Qby Qak QbMu Q1B QcZm QcZn QcOu QaR.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Theorem history_transfer_word_region(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Y7 en bs tx msg fence first held ->held base len ->YD base len watch ->w2n log+YP<=w2n base ->w2n(YE bs)+64<=w2n base -> (w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/Yci en bs tx msg fence first sender) -> (Ycv bs recipient \/Yci en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->R fin/\Ycb en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\Ycb en x bs tx msg fence first/\memory x watch=memory en watch).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YfuL en fin P value M(conj Live(conj(fun _ V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Own&Word);split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+split;[intros X V;exact(proj1(YgQD x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
rewrite(f_equal fst Same:memory y=memory x);exact Word.
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Fields&Links) &Own&Word)Frame Upper _ _;split.
+exact(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+split;[intros X V;exact(proj1(Yv4 x y bs tx msg fence first hp top Frame X(Own X V)))|].
destruct Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&Top&Limit&_).
pose proof(Ydo x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame watch);[exact Word|lia].
- intros site args Here x body ls rt r y At(Tables&Own&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/Yci z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycb z y bs tx msg fence first/\ forall a,YD msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(YZU input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New&Keep&Words).
split;[exact New|split;[exact(Yfr en z y _ _ _ _ _ Oz Keep)|]].
assert(Q:YiEP z bs tx key).
{ destruct Safe as[Sep|Cr];[now left|right;exact(YlJ z bs tx msg fence first key Cr(proj1(proj2 Tz)))]. }
refine(eq_trans(transfer_getter_tracked input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge key Q Addr(conj(proj1 Tz)(proj1(proj2 Tz)))held(Oz held Input)watch _)Word).
split;[unfold YD in Cell;lia|exists base,len;auto].
- intros u last rv Seen(Ready&Own&Word)Run.
assert(Lift:forall key,Ycv bs key \/Yci en bs tx msg fence first key ->Ynu tx key \/Yci u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yca en u _ _ _ _ _ _ Own K)]. }
destruct(history_readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&_&Keep).
split;[exact New|split].
+intros X V;exact(proj1(Keep X(Own X V))).
+exact(eq_trans(proj2(Keep held(Own held Input))base len Region(conj LogEnd KeyEnd)watch Cell)Word).
Qed.
Theorem history_transfer_word(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Y7 en bs tx msg fence first held ->held base len ->YD base len watch ->w2n log+YP<=w2n base ->w2n(YE bs)+64<=w2n base ->w2n watch+8<=w2n tx ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/Yci en bs tx msg fence first sender) -> (Ycv bs recipient \/Yci en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->R fin/\Ycb en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd.
exact(history_transfer_word_region held base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Input Region Cell LogEnd KeyEnd(or_introl WatchEnd)).
Qed.
End QcaX.
Module QcaY.
Import QcaW QcaX Qzv Qan QcaL Qaz QfZ QcaE QcZt Qdv QcG Qzq Qb3 QaD QdZ QcaF QcaH QcZw QcXJ Qae Qau Qag Qev Qb5 Qcw Qat.
Import asm.
Import Qra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBo Qdp QfZ QGJ QbZ QDl QfK QeA Qas QZ QT Qag Qaw QcK Qap Qbk QaW QaG Qah Qa6 QmG QaE QvZ Qcd Qbd QaV QQ QbF Qba Qac Qai Qbr Qdf QdF QdI QyB Qaf Qaq Qsi QJ QEp QY QN Qau Qc5 QG Qaz Qbz QlS.
Open Scope N_scope.
Import QkF Qat.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem Yigy buf cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop)input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=YGd bs pl rows n bo arr tx log buf cell dir floor anchor fence first packet(w2n stop-w2n packet)owns sel in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Yg0 start prologue en ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n anchor+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (Ycv bs sender \/Yci en bs tx anchor fence first sender) -> (Ycv bs recipient \/Yci en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Step t.
Proof.
intros builder Step D start U P Pro(out&Out&Origin)Nib Sp Pl Bounds Room Cover Sub Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Qdp.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop0& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QGJ.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(Yrx en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
pose proof(YgB en m block tx anchor fence first sender Preserve SR)as Sy.
pose proof(YgB en m block tx anchor fence first recipient Preserve RR)as Ry.
pose proof Bounds as(_&JB&BA&AT&AF).
assert(Gm:Step m).
{ refine(Yify block pl rows n bo arr tx j buf cell dir floor anchor fence first packet(w2n stop-w2n packet)owns sel(Cover _ _(or_intror(conj eq_refl eq_refl)))Room en m Me _ Old).
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Gm as(Reg&Covered).
assert(Jm:FLOOKUP(globals m)(strlit "journal")=Some(ValWord j))by now rewrite G.
assert(Cm:FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by now rewrite G.
split.
- exact(Yigw input ctxt s0 k lower block pl rows n bo arr tx j buf cell dir floor anchor fence first packet stop owns m t v sender recipient D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Origin Move)))At Room Cover Sender Recipient Sy Ry(conj Jm Cm)Bounds ltac:(lia) (proj1 Reg)Run Time(proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
refine(YPz dir tx(w2n arr+128)sel m t Ms Covered _ DomT ByteT _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Hptr&_&Max&_).
unfold Yn in Hptr,H0;rewrite Hptr in H0;injection H0 as<-.
destruct(Yie(Yh guestFn_move_ether)m t(w2n hp)_(proj1 Ms)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp&Hnew&Span).
exists newhp;exact(conj Hnew(proj1 Span)).
*refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_move_ether,m)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*refine(Yao(Yag false)Yht _(Yh guestFn_move_ether,m)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
*intros base len Own High End watch Cell.
pose proof(history_transfer_word owns base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient D At(proj1(proj1 Reg)) (Sub base len Own)Cell ltac:(lia)ltac:(lia)ltac:(unfold YD in Cell;lia)Initial U P Run Time ltac:(lia)Sender Recipient Sy Ry Order ltac:(now rewrite G)Before BeforeTx Jm Cm)as(_&_&Keep).
exact Keep.
Qed.
End QcaY.
Module QcaZ.
Import QcaU QSr QKv QzG Qbl Qra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import Qoa QCm QEF QL7 QZ QT Qb1 Qap Qcf QbD QaE QaV Qfp Qbo Qql QQ QjM Qbu Qac Qaq QJ Qab QlZ QcVx Qfb Qsv QN QG Qkh Qar Qa7.
Open Scope N_scope.
Import QkF QiM Qat QyE QMm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
  Section Registered.
Context(cacheTag:YfQ)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context(G:S->Prop)(Keep:forall x y,mapped x ->YlR x y ->G x ->G y).
Local Abbreviation Q:=(YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\Yp3 h x ev).
Lemma Yigz f0 pre r: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->YZ h ->Layout h ->G h -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args -> (f=strlit "get_account" ->QKv.sender_site site=true) ->forall x p ls rt rv z,reached(before_mark Yb8(Yh f0))h site x ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->Q z/\G z) ->evaluate(before_mark Yb8(Yh f0),h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\Layout pre/\G pre/\Yl pre ev 88=Yl h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(YiVj h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\Yigo G x).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(YtI cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(Yigr G x y Heap Snap). }
assert(Inv:((Ylt h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\YZ pre) /\ record_words h pre rec).
{ refine(YgYO h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec) (Yigq G Keep _ Snap)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(YI _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(Yigp G z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yigp G h M Init)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj(Yigq G Keep _ Snap)Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End QcaZ.
Module Qcaa.
Import QcaZ QKv Qbl QzG QXF QVs Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import QT Qli QaF Qcf Qft QbD QaE QaV QQ QbF QjM Qbu Qac Qaq QJ Qab QYe QyE Qfb QY QG Qar.
Open Scope N_scope.
Import QkF QiM Qat QcaU QcZw Qbo Qb1 Qql Qap QZ.
Section TrackCache.
Context(cacheTag:YfQ).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yih0(start s h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower:let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->mapped start ->lower<=clock t ->(op=241 \/op=242) ->evaluate(Yh f0,h)=(r,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YaE h ev rec ->Yad h ev ->YZ h ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let Q:=YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in(forall site f args x p ls rt rv z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") -> (f=strlit "get_account" ->QKv.sender_site site=true) ->reached(before_mark Yb8(Yh f0))h site x ->YJ site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Q z/\G z) ->forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yl pre ev 88=Yl h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(Yigz cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)f0 pre result ltac:(tauto) (path_mapped _ _ _ _ Ms Hit)Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here Sender x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(Yifz bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv(proj1 M) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix)as(B&Fwd);exact(conj B(Fwd Reg)).
- pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
assert(Wm:Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaR _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive Visit)as No.
subst f;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Options:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Wm as[W|W];[apply Ync in W;cbn[Yh4 List.map List.In]in W;clear -W Ne;intuition congruence|tauto]. }
exact(Wr site f args x p ls rt rv z Options Sender Visit Here(reached_trans _ _ _ _ _ _ Hit At)Ix Reg Enter Body Good(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End Qcaa.
Module Qcab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import QT Qli QaF Qcf Qft QbD QaE QaV QQ QbF QjM Qbu Qac Qaq QJ Qab QYe QyE Qfb QlI QY QG Qar.
Open Scope N_scope.
Import QkF QiM Qat QcaU QcZw Qbo Qb1 Qql Qap QZ.
Section TrackCache.
Context(cacheTag:YfQ).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yih1(start s h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower:let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->mapped start ->lower<=clock t ->(op=244 \/op=250) ->evaluate(Yh f0,h)=(r,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YaE h ev rec ->Yad h ev ->YZ h ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let Q:=YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in(forall site f args x p ls rt rv z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->reached(Ydu(Yh f0))h site x ->YJ site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->Q x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Q z/\G z) ->forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yl pre ev 88=Yl h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(Yigs cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)f0 pre result Kind(path_mapped _ _ _ _ Ms Hit)Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(Yg4 YgI _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply Ync in Name;cbn[Yh4 List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(Yifz bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv(proj1 M) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix)as(B&Fwd);exact(conj B(Fwd Reg)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence)Visit Here(reached_trans _ _ _ _ _ _ Hit At)Ix Reg Enter Body Good(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End Qcab.
Module Qcac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QiD QbYq Qas QZ QT QU Qco Qaa QaE QQ Qbu Qac Qaq QJ Qll QkB QN Qat SiteTracker Qad.
Import QcVT QcaA Qfb QbX8 QaR QaD Q9Y QkM QYW Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yih2(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z/\forall base len watch,X base len ->YD base len watch ->memory z watch=memory x watch.
Proof.
intros M B At Here En Run Old.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc&High&Rs&Sep).
destruct(YiUt o bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run(conj Rs Pl))as((Rnew&Pnew) &_).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygj o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl y msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
set(O:=fun b len=>X b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 y bs tx msg fence first O).
{ exact(YrV y bs tx msg fence first X _(YhE x y bs tx msg fence first X eq_refl Rt)RM). }
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
split.
- split.
+refine(Yen z bs tx msg fence first O X(fun _ _ H=>or_introl H)_).
exact(YgMX y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR RO).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc(conj High(conj Rnew Sep))))).
- intros base len watch Held Cell.
exact(YigL y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR RO base len watch(or_introl Held)Cell).
Qed.
End Warm.
End Qcac.
Module Qcad.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbSV QZ QT Qqq Q0n QIF Qco Qap QaV Qsl QQ QbSU Qbr QJ Qab QcF QkB QN Qat QCO Qak QbnJ Qc2N QSf QcaB Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma launch_warm_watch(o x z:S)q ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt r:mapped x ->YH ev ->Ygs x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YGQ(set_locals ls(dec_clock x))ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->read_watch o bs tx msg fence first q x ->read_watch o bs tx msg fence first q z.
Proof.
intros Mx Fr Px(addr&Key&Rel)Enter Run Flow Old.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2F y z ex(proj1 Mx)Run). }
pose proof(Ype x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct(watch_frame o bs tx msg fence first q x y eq_refl Old)as(Eq&X&Rt&LowQ&base&len&Held&Cell).
pose proof(proj1(YhP4 X y z ev rec addr v bs pl rows n bo arr tx log builder msg fence first Fr Mx Py Rel Key Run X Rt))as Post.
split;[|exists X;split;[exact Post|split;[exact LowQ|exists base,len;auto]]].
refine(eq_trans _ Eq).
destruct Py as(_&_& (Act&_) &_&a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl y msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
destruct Rt as(h&os&fs&ws&Ptr&_&_&_&_&_&_&_&_&_&_&_&Warm&Gr&_&Bounds).
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
inversion Warm as[|spec peer specs peers Pair Rest];subst ws.
pose proof Pair as((_&Slot) &_).
change(Yl y msg 152=Word(Yo peer))in Slot.
assert(I:List.In peer((os++fs)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Same.
pose proof(Yba y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Same)as Id.
subst peer.
destruct(Bounds base len Held)as(Low&Span&Top).
refine(Ygxe y z ev hp a addr v base len Mx Act(conj(Ycr y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run Low Span Top(proj1(YfV _ _)(proj2(proj1 Gr _ I))_ _ Held)q Cell).
Qed.
End Qcad.
Module Qcae.
Import Qas Qwr Qae QcXJ Qcac QcZr QhO QkD QcZt QcG Qsl QbYo QbAX Qev Qag Qb5 Qap.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbSV QZ QT Qqq Q0n QIF Qco Qap QaV Qsl QQ QbSU QJ Qab QkB QN Qat QCO Qak Qc2N QSf Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Import QbeE QcZq QbOC QcZw Qcad QcU.
Import lemmas.
Section Warm.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation G:=(YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Lemma Yih3(x z:S)ev rec args p ls rt r:let builder:=BuilderKeyBuffer buf in owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) -> (forall b len,sel b len ->owns b len) ->mapped x ->YH ev ->Ygs x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YGQ(set_locals ls(dec_clock x))ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->G x ->G z.
Proof.
intros builder Bs Tx Fence Incl Mx Fr Px Rel0 Enter Run Flow((Reg&Links0) &Rx).
destruct Rel0 as(addr&Key&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2F y z ex(proj1 Mx)Run). }
pose proof(Ype x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct Py as(_&_& (Act&_) &_&a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl y msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
assert(WQ:Yfx6 a hp addr).
{ destruct Rel as(h&P&K).
pose proof(Ydo y hp h Hp P)as E;subst h.
destruct(YgdM y hp ev a b Rows')as(Tab&Ord&Cap).
rewrite Ord,Cap,Tab,w2n_n2w,N.mod_small in K.
- left;now rewrite Bytes.
- pose proof(proj1 Row)as(_&_&_&_&_&_&_&End&_).
pose proof(w2n_lt hp);lia. }
pose proof(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl(conj Reg(conj Links0(YPA x dir _ _ sel owns Incl Rx))))as Init.
destruct(YgQo y z ev a addr v Fr Mx Act S168 Key Run)as[Same|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z Same Init)as(A&B&_).
exact(conj(conj A B)(Yo8 _ _ _ _ x z Same Rx)).
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y entry Start Init)as(A&B&C).
assert(Me:mapped entry).
{ split;[exact(eq_trans(f_equal(@code 64 _)Start)(proj1 Mx))|exact(eq_trans(f_equal(@memaddrs 64 _)Start)(proj2 Mx))]. }
assert(Slot:Yl entry msg 152=Word(Yo a))by(rewrite<-S152;exact(f_equal(fun x=>Yl x msg 152)Start)).
assert(He:Yn entry hp)by(unfold Yn;rewrite(f_equal(@globals 64 _)Start:globals entry=globals y);exact Hp).
pose proof(Yh6 y entry hp a(f_equal(@memory 64 _)Start) (f_equal(@memaddrs 64 _)Start) (f_equal(@be 64 _)Start)Row)as Re.
pose proof(Yifo entry fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns a hp addr _ ret Bs Tx Fence Me A B C(or_introl Slot)Re He WQ T K V SetCall)as Post.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az&Bz&_).
refine(conj(conj Az Bz)_).
destruct(Yfx7 entry fin bs tx msg fence first a hp addr _ ret owns Bs Tx Fence Me(proj1 A) (or_introl Slot)Re He WQ T K V SetCall)as(_&W&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)sel y z Mx(Yo8 _ _ _ _ x y eq_refl Rx)_ Dom Byte _ _ _).
+intros q H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yf73(Yh guestFn_warm_address)y z hp(Some(panSem.Return v))ltac:(vm_compute;reflexivity)Mx Hp Al Lim Run Logic.I)as(top&Pt&_&Grow&_).
exists top;auto.
+refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+intros q len O _ _ u Cell.
rewrite(f_equal(@memory 64 _)End:memory z=memory fin), (W q len u(Incl q len O)Cell).
exact(f_equal(fun t=>memory t u)Start).
Qed.
End Warm.
End Qcae.
Module Qcaf.
Import QdU Qcaa Qlu QuM Qdl QbZ QKv Qas Qb2 QZ QT QaF Qaa Qcf QzY Qft QbD QaE QaV Qpf QKi Qql QQ QbF QjM Qbu Qac QUq QOk QXF Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE Qfb QY QaJ QN QG QIk Qg7 Qar Qah QXf QbR Qaz Qcab QcZw Qcae QX7 Qbo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QbdR QbdT QbZ QSf Qas QbSV Qb2 QZ QT QcM8 Q0n QIF Qb1 QaF Qaa Qap Qcf QzY Qft QbD QaE QcMS QaV Qpf QKi Qql QQ QbF QjM Qbu QbSU Qac Qai Qaq QJ Qab Qaj QXG QcVy QyE QcRu QcRy Qfb QY QaJ QN QG QCO QIk Qg7 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yih4 input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ h ->YZ s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev -> (forall site f args x p ls rt rv z, (f=strlit "get_account" \/op=241/\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (f=strlit "get_account" ->sender_site site=true) ->reached(YeM op)h site x ->YJ site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z -> ((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->Ycb x z bs tx msg fence first/\Layout z/\G z) ->forall pre result,evaluate(YeM op,h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yl pre ev 88=Yl h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(YTd input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(Yih0 cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower Site Hit M(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))Op Run Before After Fr Gap(YeG s h ev rec(f_equal(@Yx _)Eq)Ex) (Yem s h ev(f_equal(@Yx _)Eq)Buf)Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty Sender At Here Reach Ix Reg Enter Eval Good Lz.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiWS s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup&Key).
split.
2:{ exact(Yih3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv Bs Tx Fence Incl(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_&_&_&_&R).
exact(YiVo cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix). }
assert(Wm:Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Ty as[->|[->|[->|[->|A]]]];try(left;vm_compute;reflexivity);tauto. }
assert(Ne:f<>strlit "extend_memory")by(clear -Ty;intuition congruence).
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiVc x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycb x z bs tx msg fence first/\Layout z/\G z).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yl;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yrd h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yl in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Reg Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YJb f W Ne Nw).
- intro Kind.
refine(YT8 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Qcaf.
Module Qcag.
Import QaT.
Import HostMemory.
Import Qca0.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas QT QU Qb3 Qan Qah QQ Qac Qai QJ Q9K QcG QkY QY QN QG Qby QdZ Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qca9 QcZt QRs QRI QeO QaB Qab QbF.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation tail:=(Yoe opt).
Import QcaJ QcaK Qu2 Qda Qfv Qbt Qjr Qic QbC Qaw QxE QFo.
Import extra.
Import finite_map.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem Yih5 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->YigY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start lower.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room s t ret key(out&Init&Path)Run Time Addr Phase Block R.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite YxI in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Tm:G mid).
{ refine(Yigb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover input ctxt s0 k lower en mid key value D U P Nib Sp Pl Floor Arr _ Get _ _(YJS true s en tx key eq_refl Phase)(YDU s en bs key eq_refl Block)(cross s en eq_refl R)).
- exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(YaG empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(cross u t(eq_trans Frame(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&wm&Ptr&Align&High&L1&L2&L3&L4&L5&_).
destruct(QxE.returning_empty_account_heap_frame start b u hp Map(Qaw.Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia)Empty)as(next&Alloc&Keys).
split.
- refine(YhJ b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next(path_mapped _ _ _ _ Ms At)Reg(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Alloc _ _);apply Keys;cbn;tauto.
- exact(YtH b u bs tx msg fence first owns hp next(proj1 Reg)Alloc Links).
Qed.
End Lookup.
End Qcag.
Module Qcah.
Import Qah QXf QbR Qaz Qcab QcZw Qcae QX7 Qbo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QbdR QbdT QbZ QSf Qas QbSV Qb2 QZ QT QcM8 Q0n QIF Qb1 QaF Qaa Qap Qcf QzY Qft QbD QaE QcMS QaV Qpf QKi Qql QQ QbF QjM Qbu QbSU Qac Qai QJ Qab Qaj QXG QcVy QyE QcRu QcRy Qfb QlI QY QaJ QN QG QCO QAu QIk Qg7 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yih6 input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad h ev ->YZ h ->YZ s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 -> (forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->G z) ->forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yl pre ev 88=Yl h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Ygd op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(Y7T input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(Yih1 cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower Site Hit M(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))Op Run Before After Fr Gap(YeG s h ev rec(f_equal(@Yx _)Eq)Ex)Buf Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Reg Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(YiVs s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup&Key).
split.
2:{ exact(Yih3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv Bs Tx Fence Incl(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_&_&_&_&R).
exact(YiVo cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydz Yh4 f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiLl input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycb x z bs tx msg fence first/\Layout z/\G z).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yl;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yrd h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yl in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
enough(Index:YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YiVw cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz Index)as(Res&Post).
exact(conj Res(conj Post(Wr f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz Index))). }
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
change(reached(Ydu(Yh f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(YQD input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Qcah.
Module Qcai.
Import Qcaf QZP QZO QcaJ Qcag QcaH Qcah Qzq Qdv QdZ Qb3 QaD QXf QbR Qaz Qcab QcZw Qcae QX7 Qbo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QbdT QSf QbSV QcM8 Q0n QIF Qb1 Qap QcMS QbSU QcVy QcRu QcRy QCO Qcaa QuM Qdl QKv Qas Qb2 QZ QT Qan QaF Qft QbD QaE QaV Qpf QKi Qql QQ QbF Qbu Qac QUq QOk QXF Qai Qaq QJ Qab QYe QXG QZw QWj QyE Qfb QY QaJ QN QG Qg7 Qar QXf QbR Qaz Qcab QcZw Qcae QX7 Qbo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QbdT QSf Qas QbSV Qb2 QZ QT QcM8 Q0n QIF Qb1 Qan QaF Qap Qft QbD QaE QcMS QaV Qpf QKi Qql QQ QbF Qbu QbSU Qac Qai Qaq QJ Qab QXG QcVy QyE QcRu QcRy Qfb QY QaJ QN QG QCO Qg7 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yih7 input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ h ->YZ s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev -> (forall site f args x p ls rt rv z, (f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") -> (f=strlit "get_account" ->sender_site site=true) ->reached(YeM op)h site x ->YJ site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->G z) ->forall pre result,evaluate(YeM op,h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yl pre ev 88=Yl h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(Yih4 cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Reg Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- destruct(YiVv cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap BL After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Index Kind))as(R&Q&_).
refine(conj R(conj Q _)).
refine(YigX cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _ f args x p ls rt rv z Kind Reach Bx Old Reg Enter Eval Good Lz(Index Kind)).
refine(Yiga bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia)ltac:(lia)Incl _).
exact(Yih5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room).
- assert(Cases:f=strlit "get_account" \/op=241/\f=strlit "is_account_alive")by(clear -Names Other;tauto).
pose proof(Wr site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz)as Next.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+destruct(YiWZ cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Old)as(R&Q&_);exact(conj R(conj Q Next)).
+pose proof(YTd input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YiWY cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old)as(R&Q&_);exact(conj R(conj Q Next)).
Qed.
End TrackCache.
End Qcai.
Module Qcaj.
Import Qan QP6 QcaL Q0J Qaz QfZ QcaE QcZt Qdv QcG Qzq Qb3 QaD QdZ QcaF QcaH QcZw QcXJ QkD QiM QKi QaF Qft Qae Qfb Qau Qag Qev Qb5 Qat.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ QuM Qdl QbZ QKv Qas QzG Qb2 QT QoG Qb1 QaF Qap QaG Qft QbD QaE Qf8 QaV Qpf Qsl QQ Qac QUq QYI QSU Qai Qaq QJ Qab Qll QZX Qfb QY QaJ QN QG Qak Qg7 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma Yih8 input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->sender_site site=true ->YJ site(strlit "get_account")args ->forall x p ls rt r z,reached(YeM op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in G x ->G z.
Proof.
intros D start builder Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl(out&Init&Path)Nib Sp Pl Bounds KeyGap Room Cover Sub G(Reg&Covered).
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi8f input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Regions).
destruct(Ysk a u e x z Yb8 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi6G op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr Ev At Yes Here En Ix(YLy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a x addr Regions Key)))as(key&Key&Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiX x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Visit.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Ken:Ycp bs tx msg fence first en key).
{ destruct Key as[K|K];[now left|right].
exact(Yca x en bs tx msg fence first key(Ya0 x en _ _ _ _ _ eq_refl)K). }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
+refine(Yigc bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)en z rv key _ Run Lz Arg Ken Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Rp)).
+pose proof(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Lz(proj1 Lay)key(YwL bs tx msg fence first en key Ken(proj2(proj2 Ien)))Arg Ien owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)sel en z Mx(Yo8 _ _ _ _ x en eq_refl Covered)_ Dom Byte _ _ _).
*intros h H.
pose proof(proj1(proj1 Re))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YfYp en z(w2n hp)rv(proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
*refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_get_account,en)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*refine(Yao(Yag false)Yht _(Yh guestFn_get_account,en)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*intros b len O L _ addr Cell;apply Frozen;split;[unfold YD in Cell;lia|exists b,len;exact(conj(Sub b len O)Cell)].
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yip(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qcaj.
Module Qcak.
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
Import QaD QbZ Q00 QT QU Qan Qah QS3 QQ QbF QtJ Qnz Q2b Qac Qai QJ QkM Qnu QY QSv QaJ QaR QQ6 QN QG QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem history_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,((account_key_phase true s tx key/\Yfv s bs key) \/ (Yfp s tx 8 20 key/\Yfp s bs 72 20 key)) ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X/\frozen X bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf4c en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(Result:Yak t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first O/\frozen O bs s t).
{ destruct Kind as[(Kp&Kb)|(Kp&Kb)].
- exact(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88). }
destruct Result as(_&Own&Keep).
split;[exact(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros a(Lo&b&len&R&C).
apply Keep;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Qcak.
Module Qcal.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbf QiD QbYq QbUp Qh0 Qas QT QU Qan QaF Qaa Qah QaE Qf8 QQ QbF Qbu Qac Qai Qaq QJ QbR Qll QQN QY QN SiteTracker QG Qad.
Import Q0A Qcak Qfb Qsv QzD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem history_alive_bundle input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\frozen X bs en z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygo x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
assert(Mid:C y/\frozen X bs en y).
{ pose proof(YyU en x bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Live)as Initial.
destruct Initial as(Rt&item&address&inner& (Place&Cache) &Gaps&Loc0&High&Rows&Sep).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)X Rt)as(Next&Keep).
split;[split;[exact Next|]|exact Keep].
exists item,address,inner;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Sep))))).
- exact(YiRo input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place).
- exact(YgIV input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ intros q Tq;exact(eq_trans(f_equal(fun g=>fst g q)Data)(proj2 Mid q Tq)). }
eapply(YyU y _ bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact(proj1 Mid)].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem history_destruction_alive input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YVA h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(history_alive_bundle input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w ws X D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (YyU x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Old)Run).
Qed.
End Qcal.
Module Qcam.
Import Qaj Qcp Qcal QbUs Qct Qlj Qap Qab Qau Qca8 QcXJ QkD QcZt Qdv QcG QaD Qb3 Qcw Qev Qag Qb5 Qae Qzq QdZ Qaz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbf QiD QbYq Qh0 Qas QT QU Qan QaF Qaa Qah QaE Qf8 QQ QbF Qbu Qac Qai Qaq QJ QbR Qll QY QN SiteTracker QG Qad.
Import Q0A Qfb Qsv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yih9 input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in Yg0 start main sys ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->YH ev ->Ya9 en ev rec ->G en ->R en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\G z/\R z/\Ya9 z ev rec.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode G R(out&Init&Origin)Nib Sp Pl Bounds Gap Room Sub Fr Stack Reg Rx Live Run.
destruct(history_alive_bundle input ctxt s0 k sys en z o ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X D Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run)as(Post&Keep).
split;[exact Post|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygo x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
pose proof Bounds as(_&JB&BA&AT&AF).
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(YigI input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Origin At))) (reached_trans _ _ _ _ _ _ Sys At)B ltac:(lia)Room Sub Gap eq_refl(or_introl(or_intror Mode)) (proj1 Gx)(proj2 Gx)). }
pose proof(YgIZ input ctxt s0 k x y target _ lower bs pl rows n bo arr tx log builder msg fence first ev rec D M0(reached_trans _ _ _ _ _ _ Sys At) (proj1 I)Kp eq_refl Fr(YiU en x ev rec eq_refl Stack)U P B ltac:(lia))as Sy.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Exit.
assert(Same:Yj z=Yj last)by(subst z;reflexivity).
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top&_&_&_&H&_).
split.
- apply(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(Yi1D bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top My(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Dom Byte H _ _ Gy).
+intros;now rewrite Dg.
+intros q _;exact(f_equal(fun g=>fst g q)Data).
- split;[|exact(YiU y z ev rec(eq_trans(f_equal(@Yx _)Same)Data)Sy)].
apply(Yo8 _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm&_&Bt&_).
refine(YPz dir tx(w2n arr+128)X en last M Rx _(eq_trans Dom Dm) (eq_trans Byte Bt)_ _ _).
+intros h H0.
pose proof(proj1(proj1 Gx))as(hp&os&fs&wm&Ptr&_&Max&_).
change(Yn x h)in H0;unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yie(Yh guestFn_get_account_optional)x y(w2n hp)_(proj1 M)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q&Q&Span).
exists q;split;[unfold Yn;now rewrite Dg|exact(proj1 Span)].
+rewrite Dg;refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+rewrite Dg;refine(Yao(Yag false)Yht _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+intros base len Own High _ watch Cell;rewrite<-(f_equal(fun st=>memory st watch)Same:memory z watch=memory last watch);apply Keep;split;[unfold YD in Cell;lia|exists base,len;auto].
Qed.
Theorem YihA input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in Yg0 start main sys ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->C x ->G x ->R x ->Ya9 x ev rec ->C z/\G z/\R z/\Ya9 z ev rec.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run G R Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YVA h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Yih9 input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w ws X cell dir floor packet stop owns ev rec D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit)Out Nib Sp Pl Bounds Gap Room Sub Fr(YiU x y ev rec eq_refl Stack) (Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg) (Yo8 _ _ _ _ x y eq_refl Covered) (YyU x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Old)Run).
Qed.
End Qcam.
Module Qcan.
Import Qcam QeK Qct Qql Qan QcaL Qaz QcaE QcZt Qdv QcG Qzq Qb3 QaD QdZ QcaF QcaH QcZw QkD QiM QKi QaF Qft Qfb Qat.
Import asm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVs QuM Qas QzG Qb2 QT Qqq Qli QoG QIF Qb1 QaF Qaa Qap QzY Qft QaE QaV QrE Qpf Qsl QQ QbF Qac QYH Qai Qaf Qaq QJ QbR Qab Qaj Q0B Q0A QlZ Qfb QY QN QG Qak QIk Qg7 Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YihB input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM 241)e P ->YJ site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeM 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->rjbL x ev rec x -> (forall b len,sel b len ->X b len) ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in G x ->G fin.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Bx Incl Origin Nib Sp Pl Bounds KeyGap Room Cover G(Reg&Covered).
destruct(Ysk a u e x fin Yb8 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7l input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YYm D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7m _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfg z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYU 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as Pin.
assert(Small:Yjw inner bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct(proj1(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X cacheTag inner Pin))as(Rt&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
split;[exact(YeA inner bs tx msg fence first sel X Rt Incl)|].
exists item,address,items;refine(conj Place(conj Gap0(conj Loc(conj _(conj Rows _))))).
- intros b len H;exact(High b len(Incl b len H)).
- intros q I b n0 c sz O;apply(Sep q I b n0 c sz).
destruct O as[O|O];[left;exact(Incl b n0 O)|now right]. }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x inner eq_refl Reg)as Re.
destruct(Yih9 input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf msg fence first _ ws sel cell dir floor packet stop owns ev rec D Site Rp U Saved Lz Floor Before After Work Ien Arg Range Origin Nib Sp Pl Bounds ltac:(lia)Room Cover Fe(YiU x inner ev rec eq_refl(proj1(proj1(proj1 Bx))))Re(Yo8 _ _ _ _ x inner eq_refl Covered)Small Run)as(_&Post&Read&_).
exact(conj Post Read).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qcan.
Module Qcao.
Import Qcai Qcaj Qcan Qcaf QZP QZO QcaJ Qcag QcaH Qcah Qzq Qdv QdZ Qb3 QaD QXf QbR Qaz Qcab QcZw Qcae QX7 Qbo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QbdT QSf QbSV QcM8 Q0n QIF Qb1 Qap QcMS QbSU QcVy QcRu QcRy QCO Qcaa QuM Qdl Qas Qb2 QZ QT Qan QaF Qft QbD QaE QaV Qpf QKi Qql QQ QbF Qbu Qac QUq QOk QXF Qai QJ Qab QYe QXG QZw QWj QyE Qfb QY QaJ QN QG Qg7 Qar QXf QbR Qaz Qcab QcZw Qcae QX7 Qbo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QbdT QSf Qas QbSV Qb2 QZ QT QcM8 Q0n QIF Qb1 Qan QaF Qap Qft QbD QaE QcMS QaV Qpf QKi Qql QQ QbF Qbu QbSU Qac Qai QJ Qab QXG QcVy QyE QcRu QcRy Qfb QY QaJ QN QG QCO Qg7 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YihC input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ h ->YZ s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev -> (forall b len,sel b len ->X b len) ->forall pre result,evaluate(YeM op,h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yl pre ev 88=Yl h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ InX.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
refine(Yih7 cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Room Seed Init RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Cases Sender At Here Reach Bx Old Reg Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Cases as[->|[-> ->]].
+exact(Yih8 input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns sel D BL After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Origin Nib Sp Pl Bounds KeyGap Room Cover Incl Reg).
+pose proof(YTd input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
exact(YihB cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X cell dir floor packet stop owns sel D Work BL After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old Bx InX Origin Nib Sp Pl Bounds KeyGap Room Cover Reg).
Qed.
End TrackCache.
End Qcao.
Module Qcap.
Import Qac QcZw Qbya QbnH Qct Qra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Qbeq Qbes QNA QbcG Q3c QbZ1 QbZ7 QzG QT QeY Qb1 QaF Qap Qbl QaG Q7k QaV Qbo Qql QaM QQ QbF Qai Qb4 QJ Qab Qaj QlZ Qfb QY QN QG Qlk Qar Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma YihD input ctxt s0 k lower(s h t:S)f0 r ev rec ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t -> (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Reg x in(forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre) -> (forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->rjbL h ev rec pre ->Layout pre ->Reg mid/\Ycs mid) ->Reg t/\Ycs t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->Ytp pre t ev ->Reg t/\Ycs t).
{ intros pre Mp((Ex&_) &_) (L&Snap)Tail.
destruct(YkK pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ylt pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
destruct(YhIk pre t Path)as(Dom&Byte&Keys).
split;[|exists ev,rec;auto].
exact(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t Mp Dom Byte Keys(Ygxc pre t Path)Snap). }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygeq h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L).
destruct(Reject t(YI _ _ _ _ Early Mh)LiveP L(Y2e t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(Ytp pre t ev))as[Tail|No].
{ destruct(Reject pre(YI _ _ _ _ Run Mh)LiveP L Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
destruct(evaluate(Ybn,en))as[res z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Ygf5 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Post&child&cr&F&Floor&Fit&Stack).
split.
- refine(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t(YI _ _ _ _ Call(path_mapped _ _ _ _ Mh Reach))_ Post).
exact(conj(f_equal(@globals 64 _)Back)(conj(f_equal(@memaddrs 64 _)Back)(conj(f_equal(@be 64 _)Back) (fun a _=>f_equal(fun x=>memory x a)Back)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(YiU mid t child cr(f_equal(@Yx _)Back)Stack)))).
Qed.
End Loss.
End TrackCache.
End Qcap.
Module Qcaq.
Import Qcp Qc5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM Qdl Qb2 QT Qb1 QaF Qap Qft QbD Qah Qpf QQ Qac QSU QcPE Qai QJ Qab QbgK QY QaJ QN QG Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YihE input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre,evaluate(YeM op,h)=(None,pre) ->Yav pre ->Ybu pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YgiF h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YiF2 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)as((Cells&Reg) & (R&_&Reads) &Journal).
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Time bs tx Bs Ts)as(Order&Linked&_).
assert(Tables:Ybu pre bs pl rows n bo arr tx log builder msg fence first)by exact(conj R(conj Reads(conj Order Linked))).
destruct(YLy 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Cells)(fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End Qcaq.
Module Qcar.
Import QcaJ Qcag QcaH Qcah Qzq Qdv QdZ Qb3 QaD QXf QbR Qaz Qcab QcZw Qcae QX7 Qbo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QbdT QSf Qas QbSV Qb2 QZ QT QcM8 Q0n QIF Qb1 Qan QaF Qap Qft QbD QaE QcMS QaV Qpf QKi Qql QQ QbF Qbu QbSU Qai QJ Qab QXG QcVy QyE QcRu QcRy Qfb QlI QY QaJ QN QG QCO Qg7 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YihF input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad h ev ->YZ h ->YZ s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout h ->G h ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\G pre/\Yl pre ev 88=Yl h ev 88.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap Ex Buf Ah Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;left;right;auto).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
refine(Yih6 cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D Site Hit U P Body Low Fa Op Eq Run Flow BL After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Owned Room Seed Init RM Lay Links W1 W2 _).
refine(YigX cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room s lower ws kb X input ctxt s0 k ev rec D Site U P BL After Ms Fr Gap _).
refine(Yiga bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover Room Bounds input ctxt s0 k lower s sel cacheTag ws kb X D Origin U P Nib Sp Pl ltac:(lia)ltac:(lia)Incl _).
exact(Yih5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room).
Qed.
End TrackCache.
End Qcar.
Module Qcas.
Import Qbv QY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qbdv Q18 Qbdr Qbe6 QZ QT Qa4 Qb1 Qco Qc8 Qaa QbQ Qap QaG Q4N Quk QQ Qj1 Qg5 Qqk Qac QiX QJ Qab Qaj QjY Qlr QN Qlk QUA Qar Qbu Qa2 Qbe8 QaQ QbX5 Qby Qwz QiK Qil.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbe9 QSx QbGF Qct QbP Qb4 QG.
Lemma YihG input ctxt s0 k(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->message_site s t ev rec ->Ycs t.
Proof.
intros D Root Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_) (site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len).
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygd4 Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbD hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbD;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YH7 en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yrz en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7E en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygd5 Ybn s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5o en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVJ en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40)(Ybx en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXu en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(At:reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)entry)by exact(reached_trans _ _ _ _ _ _ Root LocalStart).
assert(Ready:Ya9 entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D At(or_introl eq_refl)).
- apply(YfA2 opened entry child Placed).
+intros a(i&I& ->);apply Above.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+destruct Placed as(base&height&cap&f&top&_&_&_&_&_&_&_&T&Fp0&Bot&Fits&Max).
rewrite Gentry;exists f,top;auto. }
assert(Q:YiP entry(load_table(memory entry)child 112)).
{ pose proof(Ybx entry child 112)as L;rewrite Ptr in L;injection L as E;rewrite<-E.
exact(YdDf site entry msg(w2n msg)Room(N.le_refl _)(YCh site entry Msite Men)HighCell Qt). }
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(YiU final t child cr Final(YfaV input ctxt s0 k entry final child cr out D At Men Ready Fr Gap Q Body)).
Qed.
End Qcas.
Module Qcat.
Import Qcas QcaS QcZw Qb4 QaD Qas QEU Qag Qev Qb5 Qaq QhB Qci Qaw Qra.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Parameters.
Import Qbe9 Qbdv Q18 QbnG Qbf2 QbnQ QT Qb1 Qan Qap Qbk QbJ Qft Qah Qql QQ Qbu Qbc Qac Qq8 QJ Qaj Qfb QoQ QlI QY QN QG Qlk Qae Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YihH input ctxt s0 k op(h pre en mid:S)ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh(Yax op))h -> (op=244 \/op=250) ->evaluate(Ydu(Yh(Yax op)),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh(Yax op))h Ybn en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->YH ev ->w2n rec+104<=w2n ev ->Yqc en ev rec ->YaC en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->w2n YG<=w2n ws ->w2n bs<=w2n arr+128 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YcU cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->let Reg:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in Reg pre ->Reg mid/\Ycs mid.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch((Stack&_) &_&Arena)Fr Sep Log Cs N Front Low Sub LayoutPre Reg Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:YZ en).
{ unfold YZ,YaH;rewrite<-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(YeG pre en ev rec(eq_sym Data)Stack)as St.
pose proof(YgcW en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
pose proof(YgdC en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygxb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_&q&address&items& (_&Cache) &_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as At.
split.
2:{ exact(YihG input ctxt s0 k en mid ev rec D At Men Aen Fr Sep St Push). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
assert(Range:YgZ en).
{ destruct Aen as(p&fp&sp& (H&_) &B&L&_&_&_&A&_).
exists p;exact(conj H(conj B(conj L A))). }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base) (Ybn,en)At eq_refl _ _ Launch Logic.I(N.le_0_l _)Range)as(stop&Hz&_&Lim&Al).
pose proof(Ygfa en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygxu input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
destruct LayoutPre as(_&item&ad&inner& (Placed&Cache0) &_).
destruct(Yk9 pre ws bs item(proj1 Cache0)Placed)as(_&Bound).
refine(Yigl pre mid bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes top stop sel(YI _ _ _ _ Prefix(path_mapped _ _ _ _ M GlobalHit))Sub Low Htop Init Hz Al(conj Growth Lim)_ Dom Byte _).
- intros name[<-|[<-|[<-|[<-|[]]]]];rewrite(f_equal snd Data:globals pre=globals en).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+refine(Yao(strlit "bal_accounts")Yht _(Ybn,en)(proj1 Men)_ _ _ Launch);vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(Ybn,en)(proj1 Men)_ _ _ Launch);vm_compute;reflexivity.
- intros a Above Below;apply Mem;lia.
Qed.
End TrackCache.
End Qcat.
Module Qcau.
Import QcZw Qbya QbnH QZ Qct Qra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QNA QbcG QbZ1 QbZ0 QbZ7 QT QeY Qb1 QaF Qap QaG QGj Q7k QbP QaV QbEJ Qbo Qql QaM QQ QbF QjM Qac Qai Qb4 Qq8 QJ Qab Qaj QlZ Qfb QlI QY QN QG Qlk Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma YihI input ctxt s0 k lower(s h t:S)f0 r ev rec ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Reg x in(forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\Yl pre ev 88=Yl h ev 88) -> (forall pre en mid,evaluate(Ydu(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybn en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->Layout pre ->Yl pre ev 88=Yl h ev 88 -> (exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->Reg mid/\Ycs mid) ->Reg t/\Ycs t.
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
assert(Reject:forall pre,mapped pre ->rjbL h ev rec pre ->Layout pre ->Ytp pre t ev ->Reg t/\Ycs t).
{ intros pre Mp((Ex&_) &_) (L&Snap)Tail.
destruct(YkK pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ylt pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
destruct(YhIk pre t Path)as(Dom&Byte&Keys).
split;[|exists ev,rec;auto].
exact(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre t Mp Dom Byte Keys(Ygxc pre t Path)Snap). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- destruct(YfRT op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP& (Pin&Rpre) &Log).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP(conj Pin Rpre)Log(ex_intro _ _ eq_refl) (One eq_refl))as(Post&child&cr&F&Floor&Fit&Stack).
pose proof(One eq_refl)as Final.
split.
- refine(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room mid t(YI _ _ _ _ E(path_mapped _ _ _ _ Mh R))_ Post).
exact(conj(f_equal(@globals 64 _)Final)(conj(f_equal(@memaddrs 64 _)Final)(conj(f_equal(@be 64 _)Final) (fun a _=>f_equal(fun x=>memory x a)Final)))).
- exists child,cr;exact(conj F(conj Floor(conj Fit(YiU mid t child cr(f_equal(@Yx _)Final)Stack)))). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(YgRL en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(Reject pre(YI _ _ _ _ Run Mh)LiveP(conj Pin Rpre) (YgRS h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YfRU op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP& (Pin&Rpre) &Log);exact(Reject t(YI _ _ _ _ Early Mh)LiveP(conj Pin Rpre)(Y2e t ev)). }
destruct(Prefix pre None Run I)as(LiveP& (Pin&Rpre) &Log).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre(YI _ _ _ _ Run Mh)LiveP(conj Pin Rpre) (YgRY h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End TrackCache.
End Qcau.
Module Qcav.
Import QcZh Qct QcaQ Qc5 Qj7 Qdl QcLn Qan Qae QaD Qb3 QcaP QcZw QcZt Qdv Qzq QdZ Qra.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcLv QcOl QcRP QcRQ Q1j QcW9 QcOm Qvv QGk QH8 QGl QeA QZ Qhw Qag QC1 QcK QbQ Qap QzN QGL Qy3 QIG QIK Qzi Qkc QE6 QcaR QcaV QcaY QcZg QEU Qbdv QbgS QbZ Qzv Qxd QCi QDs Qbgb QbgV Qil Qan Qaa QbP Qaj QlZ QIC QcWG QID QIz Qsv QoQ Qcao Qcap Qcaq QfZ QD9 QDQ Qdl Qas QT QaF Qbk QaG Qpf QQ QbF Qbu Qac Qai Qb4 QJ Qab QFd QyE QEI Qfb QY QN Qc5 QG Qae Qbb Qar Q18 Qcar Qcat Qcau QcaJ Qcag QcaH Qcah Qzq Qdv QdZ Qb3 QaD Qah QXf Qcab QcZw Qcae QX7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QbdT QbZ QSf Qas QbSV QZ QT QcM8 Q0n QIF Qan QaF Qaa Qap QcMS Qpf QKi QQ QbF Qbu QbSU Qac Qai Qb4 QJ Qab Qaj QXG QcVy QyE QcRu QcRy Qfb QY QN QG Qae QCO Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Import QtD Qj1 QbgU.
Local Example YdDt:forallb(fun key=>forallb(Qag.entry_ok key Yd2F)(functions guestAst) &&Qag.keeps_key key Yd2F(Yh guestFn_frame_open))(strlit "ws"::Yjt)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YihJ sel ws kb input ctxt s0 k lower(a u z last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop)m v ca sender(sp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->Yg0 start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbW bs tx log bo arr floor ->w2n YG<=w2n ws ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel -> (forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->YH ev ->w2n rec+104<=w2n ev ->let Q:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in reached Yz a YeQ z ->YX6 z ev rec m(n2w 2) ->Yiz z(strlit "csnap"::YfL) ->YZ z ->qbb e ev rec z ->Ybu z bs pl rows n bo arr tx log builder msg fence first ->Yl z m 32=panSem.Word ca ->Yci z bs tx msg fence first ca ->Yl z m 16=panSem.Word sender ->Ycp bs tx msg fence first z sender ->w2n m+176<=w2n sp ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->Q z ->evaluate(YeQ,z)=(Some(panSem.Return v),last) ->Q last/\Ycs last.
Proof.
intros D boot builder base U P Nib Sp Pl(o&Out&Origin)DRun Time J0 Bounds Front Seed Incl RoomP Cover Fr Sep Q Reach(_&Ez&Cz&Cm&Kind)Sc Arena Bank Tbl Target K From Sender Room Ptr Held Eval.
pose proof(reached_trans _ _ _ _ _ _ Out Origin)as Site.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(Yft z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiLa Yz a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(Ym7 z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(Yfr z op entry _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At DRun Call)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(De:memaddrs entry=memaddrs z)by(rewrite(YbH _ _ _ _ At);symmetry;exact(YbH _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).
assert(Keys:forall key,List.In key(strlit "ws"::Yjt) ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)YdDt key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;split;reflexivity).
pose proof(path_mapped _ _ _ _ M Entry)as Mi.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D Entry(or_introl eq_refl))as Em.
assert(Mode:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
split.
2:{ assert(St:Ya9 entry child cr).
{ refine(Yifm op opened entry ev rec m child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)_ _ _ Bound Msg Tag Open G Act C Other Fc Em).
- unfold YF;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge. }
exists child,cr;refine(conj Fc(conj Bottom(conj Gap _))).
exact(YiU final last child cr End(Yifk input ctxt s0 k lower entry final child cr out m D M Entry Mi St Fc Gap Bottom Link Mode U P TimeE Call)). }
assert(Started:Q final).
2:{ refine(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned RoomP final last(YI _ _ _ _ Call Mi)_ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dl(eq_sym(eq_trans Df De)))(conj(eq_trans Bl(eq_sym(eq_trans Bf Be0))) (fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(Yigk bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen Owned RoomP entry final child cr out Mi Em Act C Fc Bottom Gap _ Call).
intros p y r Pro Eq Body Flow.
pose proof(N.le_trans _ _ _ TimeE(Ya7 _ _ _ _ _ _ _ _ Pro Call Body))as TimeP.
pose proof(reached_trans _ _ _ _ _ _ Entry Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:Q p).
{ refine(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned RoomP z p Mz(eq_trans(f_equal(@memaddrs 64 _)Eq)De) (eq_trans(f_equal(@be 64 _)Eq)Be0)_ _ Held).
- intros key I;rewrite(f_equal globals Eq:globals p=globals entry);exact(Keys key(or_intror I)).
- intros q L;rewrite(f_equal memory Eq:memory p=memory entry);apply Lower;lia. }
destruct Seed as(_&item&ad&inner& (Placed&Cache) &_).
destruct(Yk9 a ws bs item(proj1 Cache)Placed)as(_&Limit).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals Eq:globals p=globals entry),Keys by now left.
rewrite(dispatch_journal input ctxt s0 k a _ z(strlit "ws")D Site Reach ltac:(split;vm_compute;reflexivity));exact World. }
assert(Ap:YF p child)by(change(YF(Yj p)child);now rewrite Eq).
pose proof Bounds as(BL&LB&BA&AT&AF).
refine(Yigt bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen(fun b len H=>Cover b len(or_introl H))ltac:(lia)Owned RoomP input ctxt s0 k p y child(cr+n2w 103)%w lower r ws D Visit Ap Fc ltac:(lia)_ _ Front ltac:(lia)W Initial Body Flow TimeP _).
- change(Yhy(Yj p)child(cr+n2w 103)%w);rewrite Eq;exact Fresh.
- intros w High;exact(Y0C input ctxt s0 k lower entry p cr child m D U P Entry ltac:(now rewrite Call)Act Fc Link Bottom Mode Pro Eq w ltac:(lia)).
- assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory Eq:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals Eq).
exact(Yigy buf cell dir floor packet stop owns chosen input ctxt s0 k lower p r y child m bs pl rows n bo arr tx log msg fence first sender ca D U P Visit(ex_intro _ o(conj Out(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ At Pro))))Nib Sp Pl Bounds RoomP Cover Incl Initial Body TimeP Ap Fc(eq_trans(Cells _ _)Link) (Yd0 entry p _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Te)ltac:(now rewrite H) (eq_trans(Cells _ _)Sent) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ Eq)SenderEntry) (YgB entry p _ _ _ _ _ ca(Ya0 entry p _ _ _ _ _ Eq) (or_intror Ke))).
Qed.
End TrackCache.
End Qcav.
Module Qcaw.
Import Qaj Qb4 Qct Qcav QcaQ Qc5 Qj7 Qdl QcLn Qan QaD Qb3 QcaP QcZw QkD QcZt Qdv Qzq QdZ Qra.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ Qvv Qbg3 QeA Qas QZ Qhw QU QC1 QcLv QwB QaF Qaa Qap Qah Qs4 QrE QQ QcOl Qac Qai QzN QJ Qab QGL QcRP QcRQ Qy3 Q1j QcW9 QcOm QlZ Qzi Qfb Qsv QY QN Qkc QG QE6 Qaz Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YihK sel ws kb input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->Yg0 start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->YH ev ->w2n rec+104<=w2n ev ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Yu0 w msg ->evaluate(YhP,w)=(None,mid) ->let Q:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Q w ->exists child z last rv ca sender(sp:word 64),reached Yz a YeQ z/\ YX6 z ev rec child(n2w 2) /\Yiz z(strlit "csnap"::YfL) /\ YZ z/\qbb e ev rec z/\Ybu z bs pl rows n bo arr tx log builder msg fence first/\ Yl z child 32=panSem.Word ca/\Yci z bs tx msg fence first ca/\ Yl z child 16=panSem.Word sender/\Ycp bs tx msg fence first z sender/\ w2n child+176<=w2n sp/\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child) /\ Q z/\evaluate(YeQ,z)=(Some(panSem.Return rv),last) /\Yj mid=Yj last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run Q(Reg&Covered).
destruct Under as(out&Init&Route).
pose proof(reached_trans _ _ _ _ _ _ Init Route)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiE2 w mid ev rec(proj1 Mw)(proj2(YiBG w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiE3 w s msg Frame Seed Launch)as Start.
destruct(YRP s bs pl rows n bo arr tx log builder msg fence first Start(Yfg w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi5A s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi5B input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(Yho e w s ev rec Frame Bank)Pre))as Iz.
destruct(YiBH bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yft s ev rec(proj1(proj1(Yho e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
assert(Qs:Q s)by exact(conj(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg) (Yo8 _ _ _ _ w s Frame Covered)).
pose proof(Yigh bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z D U P Nib Sponge Bl Arr(ex_intro _ out(conj Init Route))Path Body Cut Ms T J Geo GapKey Sub RoomP Cover Cm Cell K Kind Sp Pre Qs)as Qz.
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yl;apply Above;lia. }
assert(Child:child=m).
{ destruct Bind as(_&_&_&L&_).
unfold Ya in Cm,L;rewrite Names in L by auto;rewrite Cm in L;now injection L. }
subst child.
exists m,z,last,rv,ca,sender,sp.
refine(conj Visit(conj Bind(conj Keys(conj(YWY input ctxt s0 k lower _ a z D U P Root Visit Time) (conj Iz(conj Tz(conj _(conj Kz(conj _(conj _(conj Room(conj _(conj Qz(conj RunO Exit)))))))))))))).
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)].
- rewrite Close by(cbn;tauto);exact Sp.
Qed.
Lemma registered_stack_frame(x y:S):Yj y=Yj x ->Ycs x ->Ycs y.
Proof.
intros E(ev&rec&Fr&Lo&Hi&St).
exists ev,rec;exact(conj Fr(conj Lo(conj Hi(YiU x y ev rec(f_equal(@Yx _)E)St)))).
Qed.
Lemma YihL sel ws kb input ctxt s0 k lower(a u w mid e:S)v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns(chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let base:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n YG<=w2n ws ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yg0 start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->YH ev ->w2n rec+104<=w2n ev ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->let Q:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Q w ->Yu0 w msg ->evaluate(YhP,w)=(v,mid) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Q mid/\(v=None ->Ycs mid).
Proof.
intros D start builder base U P Nib Sponge Bl Front Bundle Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap Seed Q Held Launch Run Cases.
assert(Arr:w2n pl<=w2n arr+128)by(destruct Geo as(BL&LB&BA&_);lia).
destruct Cases as[->|[err ->]].
- destruct(YihK sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Fr Gap Seed Launch Run Held)as(child&z&last&rv&ca&sender&sp&Visit&Bind&Keys&Arena&Bank&Tables&To&Key&From&Read&Space&Ptr&Qz&Call&Exit).
destruct(YihJ cacheTag sel ws kb input ctxt s0 k lower a u z last e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen child rv ca sender sp D U P Nib Sponge Bl Under Body Cut Journal Geo Front Bundle Sub RoomP Cover Fr Gap Visit Bind Keys Arena Bank Tables To Key From Read Space Ptr Qz Call)as((R&C) &Stack).
split;[|intro;exact(registered_stack_frame last mid Exit Stack)].
exact(conj(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last mid Exit R) (Yo8 _ _ _ _ last mid Exit C)).
- split;[|discriminate].
exact(Yigi cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first err cell dir floor packet stop owns chosen D U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo GapKey Sub RoomP Cover Seed Launch Run Held).
Qed.
End TrackCache.
End Qcaw.
Module Qcax.
Import Qcaw.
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
Import SourceSemantics Parameters.
Import panLang.
Import QZ Qek QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaR QbZ QTx.
Definition YihM(s:state 64 HostMemory.HostMemory)bs tx msg fence first:= (exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yl s msg 32=Word ptr) \/ (Yy2 s msg/\exists key extra,Yl s msg 32=Word key/\ Y7 s bs tx msg fence first extra/\Ycg 20 extra key).
Lemma YihN(s:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns ->YihM s bs tx msg fence first ->exists wider:word 64->N->Prop,Y7 s bs tx msg fence first wider/\ (forall b len,owns b len ->wider b len) /\ ((exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yl s msg 32=Word ptr) \/ (exists key,Yl s msg 32=Word key/\aligned 3 key=true/\w2n msg+176<=w2n key/\Ycg 20 wider key)).
Proof.
intros R[Low|(Place&key&extra&Name&T&Q)].
- exists owns;auto.
- exists(fun b len=>owns b len \/extra b len).
split;[exact(Yi6 s bs tx msg fence first owns extra R T)|split;[auto|]].
destruct(Place key Name)as(A&L).
right;exists key;refine(conj Name(conj A(conj L(conj(proj1 Q)_)))).
intros a At;destruct(proj2 Q a At)as(b&len&Claim&Cell).
exists b,len;exact(conj(or_intror Claim)Cell).
Qed.
End Qcax.
Module Qcay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qaa QbR Qab QqA QN Qau Qat Qae QcC.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD QeF QaR.
  Definition YihO(bs arr:word 64) (item:table_instance) :=forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n arr+128<=w2n b.
Lemma YihP(start s:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item owns:Ya1 start world ->Ycm s world bs ->Yay s world item ->YihO bs arr item ->Y7 s bs tx msg fence first owns -> (forall b len,YV item b len ->w2n arr+128<=w2n b ->owns b len) ->YdM start s bs arr.
Proof.
intros Work Placed(h&Ptr&_&_&_&Cache)Gap(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&Bl&_&_&Group&_)Own.
exists h,world,item;refine(conj Ptr(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Gap b len Seg)as[Low|Late];[now left|right;split;[exact Late|]].
intros top xs Bind Ready r I c k Sg.
assert(Old:forall q,List.In q old ->List.In q((old++fresh)++warm)).
{ intros q J;apply in_or_app;left;apply in_or_app;now left. }
assert(E:xs=old).
{ refine(Yif s top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(YaQ s top q(Ready q Iq)).
- intros q Iq;exact(proj1(proj1 Group q(Old q Iq))). }
subst xs;exact(proj2(proj1 Group r(Old r I))b len c k(Own b len Seg Late)Sg).
Qed.
Import QnY Qa4 QU QnL ProtectedGlobal QavX QQ QZ.
Import pan_commonProps.
Lemma YihQ key: (key=strlit "ws" \/key=strlit "heap_ptr") ->call_global_check key(preserves_key key 5)Ylp=true.
Proof. intros[-> | ->];vm_compute;reflexivity. Qed.
  Theorem YihR(start s t:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item(owns:word 64->N->Prop)packet rv:mapped s ->Ya s(strlit "out")packet ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->Ya1 start world ->Ycm s world bs ->Yay s world item ->YihO bs arr item -> (forall b len,YV item b len ->w2n arr+128<=w2n b ->YU b len packet 96/\owns b len) ->Y7 t bs tx msg fence first owns ->evaluate(Ylp,s)=(Some(panSem.Return rv),t) ->YdM start t bs arr.
Proof.
intros M Out Before End Work Place(hp&Ptr&A&Cap&Low&Cache)Gap Apart Tables Run.
assert(Keys:forall k,k=strlit "ws" \/k=strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbU k _(YbM k 5)Ylp(YihQ k K)s t _(proj1 M)Run). }
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ intros a Bound;refine(YeE1 s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
refine(YihP start t bs arr tx msg fence first world item owns Work _ _ Gap Tables(fun b len Seg Late=>proj2(Apart b len Seg Late))).
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists hp;split;[unfold Yn;rewrite Keys by auto;exact Ptr|].
refine(conj A(conj Cap(conj Low(Yjd s t hp hp world item Cache(N.le_refl _) (Keys _(or_introl eq_refl))Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold YD in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold YU in Sep;lia.
Qed.
End Qcay.
Module Qcaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qaa QbR Qab QqA QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD QeF QaR.
Import Qa4 QU QnL ProtectedGlobal QavX QQ.
Import pan_commonProps.
Import Qcay QMz Qava.
Import list.
Theorem YihS(start s t:state 64 HostMemory.HostMemory)bs arr tx msg fence first world item(owns:word 64->N->Prop)packet bytes rv:mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->Ya1 start world ->Ycm s world bs ->Yay s world item ->YihO bs arr item -> (forall b len,YV item b len ->w2n arr+128<=w2n b ->YU b len packet 96/\owns b len) ->Y7 s bs tx msg fence first owns ->evaluate(Ylp,s)=(Some(panSem.Return rv),t) ->YdM start t bs arr.
Proof.
intros M Out Room Owned End Work Place Live Gap Apart Tables Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&_&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbU k _(YbM k 5)Ylp(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
pose proof(w2n_lt hp)as Limit.
refine(YihR start s t bs arr tx msg fence first world item owns packet rv M Out ltac:(lia)ltac:(lia)Work Place Live Gap Apart _ Run).
refine(YeDq s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)Room Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;refine(YeE1 s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by lia;lia.
Qed.
End Qcaz.
Module Qr1.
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
Import QsD QcD QnY QZ QT Qag QU Qcb Qan Qtp QlG Qqh QQ Qai Qaf Qc4 QJ Qun QeF QN Qat QG Qei QjP Qae QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Lemma YihT(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:YbR s bo arr pl rows n bs c ->w2n bs<=w2n arr ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YZL s t hp bs ->YdM start s bs arr ->YdM start t bs arr.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(Yl7 s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(Yjd s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_&_& (h&log&buf&items&r&H0&_&_&_&_&_&_&_&_&Bounds&_) &_).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(YewX s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.
Theorem YihU(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:mapped s ->evaluate(YpM,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->YdM start s bs arr ->YdM start t bs arr.
Proof.
intros M Run C Before Sep.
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
refine(YihT start s(set_locals(locals s)last)bs pl rows n bo arr cell hp hp C Before H _(N.le_refl _)Dom Byte _ _ Sep).
- unfold Yn;cbn[set_locals globals];rewrite(proj1(Effects bs ltac:(lia)));exact H.
- cbn[set_locals globals];now rewrite(proj1(Effects bs ltac:(lia))).
- intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.
Theorem YihV(start s t:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Qc4.fresh_tx_call s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->YdM start s bs arr ->YdM start t bs arr.
Proof.
intros M B U P Time At Run C Before Cache.
destruct(Ys3 start s t lower M B At U P Time Run)as(h&H&Tx&_&Dom&Byte&Older).
destruct(YPJ start s t M B At Run)as(owner&stop&_&_&T&Ptr&_&Cap&_).
rewrite Tx in T;injection T as<-.
refine(YihT start s t bs pl rows n bo arr cell h stop C Before H Ptr ltac:(lia)Dom Byte _ _ Cache).
- exact(Yao _ _(proj1 YibJ)(Qc4.fresh_tx_call,s) (YN _ _(proj1 M)_ _ At)(proj2 YibJ)_ t Run).
- intros a L E _;exact(Older a L E).
Qed.
End Qr1.
Module Q36.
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
Import QcD QnY QT Qtp QlG Qqh QJ QeF QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qr1 QFm.
Import Qat Qa9 QaQ QaM QJ Qab QvP.
Import ProtectedGlobal QxA Qh5.
Import extra.
Import Qagm.
Import Qdx.
Lemma YihW(start s t:state 64 HostMemory.HostMemory)bs arr: (forall a,memory t a=memory s a) -> (forall k,List.In k[strlit "heap_ptr";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->YdM start s bs arr ->YdM start t bs arr.
Proof.
intros Mem Keys Dom Byte(hp&world&item&H&Work&Cache&Place&Gap).
exists hp,world,item;refine(conj _(conj Work(conj _(conj _ _)))).
- unfold Yn;rewrite Keys by(now left);exact H.
- eapply Yjd;[exact Cache|lia|apply Keys;now right;left|exact Dom|exact Byte|intros;apply Mem].
- destruct Place as(lo&hi&L&Forest).
pose proof Cache as(_& (_&Slot) &_&Room&_).
exists lo,hi;split;[exact L|].
eapply Yr7;[exact Forest|exact Slot|exact Room|intros;apply Mem].
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|];eapply Yewp;[exact Dom|exact Byte|exact Mem|exact R].
Qed.
End Q36.
Module Qcb0.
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
Import QT QaQ QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qags Q36 QeF QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YihX(start x y:S)bs arr:Yj y=Yj x ->YdM start x bs arr ->YdM start y bs arr.
Proof.
intros E;apply(YihW start x y bs arr).
- intros a;exact(f_equal(fun s=>memory s a)E).
- intros k _;exact(f_equal(fun s=>FLOOKUP(globals s)k)E).
- exact(f_equal(@memaddrs 64 _)E).
- exact(f_equal(@be 64 _)E).
Qed.
Section Update.
Context(root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>YdM start x bs arr).
  Definition YihY(x:S):=exists hp,Yn x hp/\w2n hp<=w2n Yy/\ forall y top,Yn y top ->w2n hp<=w2n top ->memaddrs y=memaddrs x ->be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Live y.
End Update.
End Qcb0.
Module QAm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe QbR Qab QN Qau Qat.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD QeF QaJ QaR.
Import QU QnL ProtectedGlobal QQ.
Import pan_commonProps.
Import Qcay.
Import list.
Import Qcaz Qcb0 Qbh QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition process_cache_exit(start s:S)bs arr tx msg fence first packet:=exists world item(owns:word 64->N->Prop)bytes,owns fence(w2n first-w2n fence) /\ (forall b len,YV item b len ->YU msg 176 b len) /\ owns packet bytes/\96<=bytes/\ Ya1 start world/\Ycm s world bs/\ Yay s world item/\YihO bs arr item/\ (forall b len,YV item b len ->w2n arr+128<=w2n b ->YU b len packet 96/\owns b len) /\ Y7 s bs tx msg fence first owns.
Lemma process_exit_frame(start x y:S)bs arr tx msg fence first packet:Yj y=Yj x ->process_cache_exit start x bs arr tx msg fence first packet ->process_cache_exit start y bs arr tx msg fence first packet.
Proof.
intros Frame(world&item&owns&bytes&Region&MsgGap&Own&End&Work&Place&Live&Gap&Apart&Tables).
exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
refine(conj Own(conj End(conj Work(conj _(conj _(conj Gap(conj Apart _))))))).
- change(Ycm(Yj y)world bs);rewrite Frame;exact Place.
- exact(Ypm x y world item Live(f_equal(fun s=>(memory s,globals s))Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
assert(G:Ydn y h owns((os++fs)++ws)).
{ refine(YlZ x y h h _ _ Group0(N.le_refl _) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)_).
intros;exact(f_equal(fun z=>memory z _)Frame). }
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:match goal with|- ?Z=>let app:=eval pattern y in Z in lazymatch app with ?P _=>change(P(Yj y));rewrite Frame;assumption end end.
Qed.
Theorem process_exit_to_wrapper(start mid post last ret:S)bs arr tx msg fence first packet:mapped post ->Yj post=Yj mid ->Ya post(strlit "out")packet ->evaluate(Ylp,post)=(Some(panSem.Return(ValWord packet)),last) ->Yj ret=Yj last ->w2n msg+176<=w2n packet ->process_cache_exit start mid bs arr tx msg fence first packet ->YdM start ret bs arr.
Proof.
intros M Frame Out Run Final Room Exit.
destruct(process_exit_frame start mid post bs arr tx msg fence first packet Frame Exit)as(world&item&owns&bytes&Region&MsgGap&Own&End&Work&Place&Live&Gap&Apart&Tables).
apply(YihX start last ret bs arr Final).
exact(YihS start post last bs arr tx msg fence first world item owns packet bytes _ M Out Room Own End Work Place Live Gap Apart Tables Run).
Qed.
End QAm.
Module Qcb1.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN QeR Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa9 QaR QaT.
Import QcG QbOs QcXM Qlb QcZw Qas Qwr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QTb QcD Qml QsP QAm QnY Qhe QQF.
Import Parameters.
Section Interval.
Variables(s t:S) (bs tx msg fence first hp top:word 64).
Hypotheses(H:Yn s hp) (End:Yn t top) (Al:aligned 3 top) (Grow:w2n hp<=w2n top<=w2n Yy) (Dom:memaddrs t=memaddrs s) (Byte:be t=be s).
Lemma cache_in_interval world item:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yay s world item ->Ycm s world bs ->w2n bs<=w2n hp ->Yay t world item/\Ycm t world bs.
Proof.
intros W Keep(h&Ptr&A&Cap&Low&Ready) (lo&hi&Min&Forest)Bound.
pose proof(Ydo s hp h H Ptr)as ->.
split.
- exists top;exact(conj End(conj Al(conj(proj2 Grow)(conj Low(YA4 s t hp top world item Ready(proj1 Grow)Dom Byte W Keep))))).
- pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Ready as(_& (_&Slot) &Size&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
Variables(pl rows n bo arr log buf:word 64).
Hypotheses(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")) (TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")) (Mem:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Lemma owning_interval(owns:word 64->N->Prop)world item:Y7 s bs tx msg fence first(YnU world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&Layout)(q&os&fs&ws&Target).
pose proof(Ydo s hp h H(proj1 Layout))as ->.
pose proof(Ydo s hp q H(proj1 Target))as ->.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&B&T&W&G&_).
pose proof Target as(_&_&_&_&_&_&_&_&_&_&B' &T' &W' &G' &_).
assert(E:old=os/\fresh=fs/\warm=ws).
{ split;[|split].
- refine(Yxk s hp hp bs _ _ _ B B' _ _);intros r I; [refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now left.
- refine(Yxk s hp hp tx _ _ _ T T' _ _);intros r I; [refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now right.
- refine(Yxk s hp hp msg _ _ _ W W' _ _);intros r I; [refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;now right. }
destruct E as(<- & <- & <-).
assert(Lay:Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ destruct Layout as(P&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(or_introl O)P0)]. }
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a(YKF s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C) (YuH s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
exact(YiZd s bs tx msg fence first hp old fresh warm owns Target t top End Al Grow BG TG Dom Byte Keep).
Qed.
End Interval.
Import Qe5.
Theorem packet_interval(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet(other:word 64->N->Prop)world:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 s bs tx msg fence first other ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Y7 t bs tx msg fence first other/\ Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Name Mem More(w&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s w item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&_&Slot& (_&Eq) &_&Room&_).
rewrite Name in Slot;injection Slot as<-.
pose proof Group as(h0&_&_&_&Ptr0&_&_&BT&TF&FM&MF&FH&_).
pose proof(Ydo s hp h0 H Ptr0)as ->.
assert(Low:w2n world<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
destruct(cache_in_interval s t bs hp top H Top Al Grow Dom Byte world item W Mem Live Place ltac:(lia))as(New&P).
pose proof(owning_interval s t bs tx msg fence first hp top H Top Al Grow Dom Byte pl rows n bo arr log buf BG TG ltac:(intros;apply Mem;lia))as Frame.
split;[exact(Frame other world item Group More)|split].
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ world item Group Group))))).
- exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ world item Group Tables)))))))).
Qed.
End Qcb1.
Module Q0T.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QCi Qxd QbfG QDs QbfI Qas Qgu QT QcK Qil Qap QiK QaV QQ Qac QjF QAP QdI QbCI Qaq QJ Qaj Qfb Qsv QoQ QN QG.
Open Scope N_scope.
Import QkF QiM Qat.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QMm QcaU QaU QcK Qgu.
Section Effects.
Variable Reg:S->Prop.
Definition YWO(p:S)lower f:=forall site x args b ls rt v y,reached prologue p site x ->YJ site f args ->QJ.entry_call x f args b ls rt ->reached prologue p b(set_locals ls(dec_clock x)) ->evaluate(b,set_locals ls(dec_clock x))=(v,y) ->Yah v ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->Reg y.
Definition YihZ(p:S)lower:=YWO p lower(strlit "move_ether") /\ YWO p lower(strlit "run_precompile") /\ YWO p lower(strlit "emit_transfer_log").
Theorem Yiha(p z:S)r lower: (forall x y,mapped x ->YlR x y ->Reg x ->Reg y) ->mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z ->YihZ p lower ->Reg z.
Proof.
intros Frame Mp Init Run Flow Time(Move&Dispatch&Emit).
assert(Check:Yeo YIC prologue=true)by(vm_compute;reflexivity).
set(Tracked:=Yigo Reg).
assert(Data:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(Yigr Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(Yigq Reg Frame)as Force.
refine(Force z(YvW prologue p Tracked Data YIC _ Mp _ Check p r z(reached_root _ _)(Yigp Reg p Mp Init)Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(Yigp Reg y(YI _ _ _ _ Body Mx)_).
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Writer:YWO p lower f)by(destruct(Y5T f Name)as[->|[->| ->]];assumption).
exact(Writer site x args b ls rt v y At Here Enter Visit Body Good ltac:(lia) (Force _(Data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))).
Qed.
End Effects.
End Q0T.
Module Qx9.
Import QcaS QcZw Qev Qb5 QcG Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbfL Qxd QDs QbnU Qas Qci Qag Qca Qaw QcK Qan Qap QaG Qah Qce QhB QQ Qf5 QXv QdI Qaf Qaq QJ Qfb QoQ QY QN QG Qj9 Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QCi Qxd QbfG QDs QbfI Qas QT Qag Qca QcK Qil Qap QiK QaG Qah QQ Qac QjF QdI Qaf Qaq QJ Qfb Qsv QoQ QY QN QG Qj9.
Open Scope N_scope.
Import QkF QiM Qat.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import Qcb1 QZ Qb43 Qw2 Qml Qas Qb5 Q0T QAm QsP Qk3 QaR QcG.
Section Dispatch.
Variables(bo arr pl rows n bs cell msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Definition live_child_cache(start:S) (s:S):= (Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)) /\ Yow s bs pl rows n bo arr tx log buf msg fence first/\process_cache_exit start s bs arr tx msg fence first packet.
Theorem dispatch_cache_writer input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=live_child_cache start in reached QG.entry_call start prologue p ->YF p child ->YH child ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YWO Reg p lower(strlit "run_precompile").
Proof.
intros D start Reg Root Ev Fr BsLo ArrLo site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(ws&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n ws<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Range:YgZ en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yaa _ _ _ D)as Base.
assert(Pure:Yg8 Yia=true)by(vm_compute;reflexivity).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base) (Yia,en)Hit Pure _ _ Run(Y3f r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Below;exact(Ygy4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim Above Below Run Flow). }
assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yia,en)C B _ _ Run). }
destruct(packet_interval start en y hp top bs pl rows n bo arr tx log buf msg fence first packet owns ws Ptr End Align Span Dom Byte(All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto)) (All(strlit "ws")ltac:(cbn;tauto))W Mem Tables Cold Cache)as(Group&New).
split;[split;[exact Group|]|exact New].
destruct Cold as(w0&q0&_&_&_&_&Own).
refine(proj2(Yeoh en y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first hp top(w2n ws) (YnU w0 q0 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) (or_introl(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)) (path_mapped _ _ _ _ M Hit) (conj Own Registered)Ptr End Align Span Le ltac:(lia)ltac:(lia)_ Dom Byte Mem)).
intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:apply All;cbn;tauto.
- refine(Yao(strlit "bal_accounts")Yht _(Yia,en)C _ _ _ Run);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(Yia,en)C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Dispatch.
End Qx9.
Module Qcb2.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qai QdZ Qan QhW Qh9 QY QU.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QbO QGI Qb4Z Qek QxM Qby.
Import panLang.
Import Qf5 Q2H Qb4B Qdx Qb4Y Q7P Q2G Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHe QcHE Q7P QbM2 QcHF.
Local Abbreviation getter:=(Yh guestFn_get_account).
Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en key world:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->w2n world<=w2n arr+128 ->w2n world<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en -> (forall a,watch a ->w2n world<=w2n a) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Yepw getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b&len&O& [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem transfer_read_frame(body:prog 64)world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YYH body ->Yfm YmL(phrase_tree_check YWC Yepb 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start world ->w2n YG<=w2n world ->w2n world<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len/\YD b len a) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto. }
assert(Empty:Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)body Checked(fun s=>commit_rows s tx fence/\W s)mid val _ _ _ Me Run Cut Empty Init(conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame(Q&Words).
split.
2:{ intros a Seen;rewrite<-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct(Before a Seen)as(b&len&O& [_ BoundA]).
destruct(proj1 Reg)as(h0&os&fs&wm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
pose proof(Fit b len O);lia. }
exact(YRq s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R((S&h&Ptr&A) &Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R)a Seen)(Words a Seen)). }
destruct(Yeq1 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YRg z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg(Q&Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YSC z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YRg z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YXJ x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v Code);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End Qcb2.
Module Qcb3.
Import Qad QaQ.
Import alignment.
Import Qa9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qaa Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import QnY ProtectedGlobal QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QAm QsP Qas Qby.
Import QcHl QnY QcD Qaa QZ.
Lemma live_placed_message_write(s t:S)bs hp top world item msg i:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->i<=168 ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) -> (forall b len,YV item b len ->YU msg 176 b len) ->Yay s world item ->Ycm s world bs ->Yay t world item/\Ycm t world bs.
Proof.
intros H Top Al Span Before Room Off W D B Keep Gap(h&Ptr&_&_&Low&Ready) (lo&hi&Min&Forest).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
pose proof Ready as(_& (_&Slot) &_&Earlier&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
split.
- exists top;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yjd s t hp top world item Ready(proj1 Span)W D B _).
intros b len a Reg Cell;apply Keep.
+pose proof(Yl7 s hp world item Low Ready b len Reg);unfold YD in Cell;lia.
+intros E;apply(f_equal w2n)in E;unfold YD in Cell.
destruct Reg as[(-> & ->)|Seg];[lia|destruct(Gap b len Seg);lia].
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Earlier).
intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia].
Qed.
Theorem packet_cache_message_write(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet i:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->i<=168 ->i<>152 ->i<>160 ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Span Off AA AK W G D B Keep(world&item&Gaps&Place&Live&Journal&Group) (w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr;auto);subst h.
destruct(live_placed_message_write s t bs hp top world item msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep(fun b len Seg=>proj2(proj2(Gaps b len Seg)))Live Place)as(New&P).
destruct(live_placed_message_write s t bs hp top w q msg i H Top Al Span ltac:(lia)ltac:(lia)Off W D B Keep MsgGap L Placed)as(NewQ&PQ).
split.
- exists world,item;refine(conj Gaps(conj P(conj New(conj Journal _)))).
exact(Yhpo s t bs tx msg fence first _ hp top i Off AA AK Group(or_introl(or_intror(conj eq_refl eq_refl)))H Top Al Span G D B Keep).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(Yhpo s t bs tx msg fence first owns hp top i Off AA AK Tables Region H Top Al Span G D B Keep)))))))).
Qed.
End Qcb3.
Module Qcb4.
Import Qzq.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaD Qas QT QU Qdv QcHE Qb3 Qan Qah QQ Qac Qai Qek QbO QJ Q0o Q08 QFo Qca6 Q7P QcHc QcG QkY QcHe QcHF QY QN QG QFq QbMu Q1B QdZ Qcp.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.
Theorem Yihb input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycg 20 owns sender ->Ycg 20 owns recipient ->YbC en log ->YbW bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->Yav t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo InitialRows Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym2 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->YbC u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto).
refine(proj2(proj1(proj2(YhpY en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _(fun _=>False) (fun s=>commit_rows s tx fence/\Yav s)lower ret _ Me(conj InitialRows Links)Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun _ E=>False_rect _ E)_ Run Cut)))).
- intros x z h top _ R Frame Upper(C&W);split.
+exact(YRq x z bs tx msg fence first owns h top(proj1 R)Protect Frame C).
+exact(YtH x z bs tx msg fence first owns h top(proj1 R)Frame W).
- intros b u v value[->| ->]At Body Time Reg(Rows&Held).
+assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct(YLI en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value key D U P Nib Sponge Bl Arr Floor O To Body Time Room(fun _ E=>False_rect _ E)Sub(fun _ E=>False_rect _ E)Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Body Time Room(fun _ E=>False_rect _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&End&W).
refine(conj End(conj(conj Next _)W)).
exact(proj1(YiMd getter(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value(fun _=>False)D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)To Body Time Room Sub(fun _ E=>False_rect _ E)Updates(YiMf _(or_intror(or_introl eq_refl))u lower bs tx msg fence first owns key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Addr Operand)Reg Held)).
+assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct(YId en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand);destruct Geo as(BL&LB&BA&AT&AF);destruct(J _ u At)as(Ju&Cap).
destruct(YigD u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value(path_mapped _ _ _ _ Me At)Addr Operand Sub Room BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body Held)as(Next&End&L).
exact(conj End(conj(conj Next L)(fun _ E=>False_rect _ E))).
Qed.
End Qcb4.
Module Qcb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL QZ QT QbGA QcK QgH Qh6 Qaa QbQ Qap Qam QaG QbP QaV QQ Qac Qbr QdI Qaq QJ QaU Qab Qaj QFo QbGD QcG QkS Q9m QY QN QT5 Qj9 QbB4 QA9 Qae Qby Qcp QfP QMz QdX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Transfers.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
  Definition Yihc(Inv:state 64 F->Prop):= (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y) /\ (forall x y hp q r,mapped x ->table_heap_frame x y hp hp -> (q=Yh guestFn_frame_exception \/globals y=globals x) ->evaluate(q,x)=(r,y) ->Inv x ->Inv y).
Definition Yihd(Inv:state 64 F->Prop) (s:state 64 F)lower:=forall en,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->lower<=clock(snd(evaluate(prologue,en))) ->reg en ->forall site f args x body ls rt r z,YfaH f=true ->YJ site f args ->reached Ywq(YFh en msg)site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->reg x ->Yav x ->reg z ->Inv x ->Yav z/\Inv z.
Theorem Yihe(Inv:state 64 F->Prop)(s t:state 64 F)child rec ret lower(watch:word 64->Prop):watch(msg+n2w 104)%w -> (forall a,watch a ->w2n a+8<=w2n packet \/Yfq child rec a) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YF s child ->YH child ->empty_word s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yl s msg 104=Word(n2w 0) ->Yl s child 112=Word msg ->YfaQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s lower ->Yihc Inv ->Inv s ->Yihd Inv s lower ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yav s ->reg t/\Yav t/\Inv t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros CodeCell Safe M Owned Room Active Fr Empty Cur Low Gap Zero Link Sites(Data&Heap)Seed Actions Run Time Init Links.
set(G:=fun x:state 64 F=>reg x/\(forall a,watch a ->memory x a=memory s a) /\Yav x/\Inv x).
assert(Initial:G s)by exact(conj Init(conj(fun _ _=>eq_refl) (conj Links Seed))).
assert(Same:forall x y,Yj y=Yj x ->G x ->G y).
{ intros x y E(R&W&V&IX);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a K))|split;[exact(Ycc x y E V)|]].
exact(Data x y(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)IX). }
assert(Scratch:forall q(x y:state 64 F)r,mapped x ->Yetp x y ->(q=Yh guestFn_frame_exception \/globals y=globals x) ->evaluate(q,x)=(r,y) ->(forall a,Yfq child rec a ->memory y a=memory x a) ->G x ->G y).
{ intros q x y r Mx(Keys&Words)Kind Ex High(R&W&V&IX).
destruct(evaluate_invariants _ _ _ _ Ex)as(Dom&_&Byte&_).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Mx R Owned Room Frame _ _);apply Keys;cbn;tauto|].
split;[|exact(conj(YtH x y bs tx msg fence first owns hp hp(proj1 R)Frame V)(Heap x y hp q r Mx Frame Kind Ex IX))].
intros a K;refine(eq_trans _(W a K));destruct(Safe a K)as[B|A];[apply Words;destruct(Fits _ _ Owned)as(_&_&Hi);lia|exact(High a A)]. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte(R&W&V&IX);pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(Data x y Eq Dom Byte IX)as IY;injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros a K;rewrite Mem;exact(W a K)|exact(conj(YtH x y bs tx msg fence first owns h h(proj1 R)H V)IY)]]. }
destruct(YW9 s t ret(proj1 M)Run)as(en&z&before&last&Entry&C&At&Path&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->Yah r ->G z).
{ intros r Ev Good;assert(LinkEn:Yl en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yl z child 112)Entry)Link)).
assert(Aen:YF en child)by(change(YF(Yj en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(Ycr en child 112 Men Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Ywq Yly)(YFh en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(Y0w en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en Ywq(YFh en msg))by(eapply reached_child;[exact Both|constructor]).
refine(YfaI en z child msg r G Men Aen Den LinkEn Move _ _(Same s en Entry Initial)Ev Good).
- intros x(_&W&_);unfold Yl;rewrite(W _ CodeCell);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(YaP _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Pre(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(YaP _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx)as((Ry&Keep) &Logs).
split;[exact Ry|split;[intros a K;exact(eq_trans(Keep a K)(proj1(proj2 Px)a K))|]].
exact(Actions en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx(proj1(proj2(proj2 Px)))Ry(proj2(proj2(proj2 Px)))). }
assert(Work:G before/\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v&Ev&Done&E)|(err&handler&Ev&Err&E&Hcode&Catch)].
- split;[exact(Same z before E(Body _ Ev Logic.I))|].
split;[rewrite(f_equal(@globals _ _)E:globals before=globals z),(proj2(YczM en z _ C Ev)),(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur|].
change(mapped(Yj before));rewrite E;exact(YI _ _ _ _ Ev Men).
- destruct(Yiv handler before err Hcode Err Catch)as(v&ls&u&rv&_&Arg&Hand&Res).
set(h:=set_locals ls(dec_clock handler))in*.
assert(Eh:Yj h=Yj z)by exact E.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite Eh;exact(YI _ _ _ _ Ev Men)).
pose proof(YczM en z _ C Ev)as(A&K).
assert(Ah:YF h child)by(unfold YF;rewrite(f_equal(@globals _ _)Eh:globals h=globals z),A,(f_equal(@globals _ _)Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eh:globals h=globals z),K,(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur).
assert(Em:empty_word h)by(change(empty_word(Yj h));rewrite Eh;refine(Yuv _ en z _ _ _ Ev);change(empty_word(Yj en));now rewrite Entry).
pose proof(Yetw h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
split;[apply(Same u before Res);exact(Scratch _ h u _ Mh Foot(or_introl eq_refl)Hand(proj2(Ypr h u child rec v rv Ysi handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand)) (Same z h Eh(Body _ Ev eq_refl)))|].
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YNU h u child rec rv(proj1 Mh)Ah Kh Hand)))|].
change(mapped(Yj before));rewrite Res;exact(YI _ _ _ _ Hand Mh). }
destruct Work as(Gb&Kb&Mb);enough(G t)by exact(conj(proj1 H)(conj(proj1(proj2(proj2 H)))(conj(proj2(proj2(proj2 H)))(proj1(proj2 H))))).
apply(Same last t End).
destruct(YLE before last rec ret Kb Tail)as(Gl&Stores).
apply(Scratch Y8V before last(Some(panSem.Return ret))Mb);[|exact(or_intror Gl)|exact Tail| |exact Gb].
2:{ intros a A;destruct Stores as[E|(_&Keep)];[now rewrite E|exact(Keep a(proj2 A))]. }
split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_&Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top.
rewrite Yq in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Transfers.
End Qcb5.
Module Qcb6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QajO QfV QaB QT QU QQ QaWh Qac Qab Qaj Qaf QJ Qbj QN Qa2a Qae Qby Qak QajP QaA Qad.
Module Receiver.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(Y7f(strlit "r")) (Seq add_amount(Seq(YdbT(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yihf {F}(s t:state 64 F)(R:state 64 F->Prop)ret: (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->mapped s ->R s -> (forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) -> (forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YTq _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaG(Y7f(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbW before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaG add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Ydh copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YN _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Yt3 F 8(strlit "u256_add")eq_refl vals fn ls' sh L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yj sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUD copied sum(strlit "nb")(strlit "u256_add")_ _ _ _ ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaG(YdbT(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YdbY sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yac hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yn;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(YdbU sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YI _ _ _ _ Write(YI _ _ _ _ Add(YI _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaG commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply Yqg in Return;subst finish.
destruct(Ydh updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yal updated _ _ _ _ _ _ _ _(YN _ _(proj1 Map)_ _ AtCommit) (proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End Receiver.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qagp QT QU QbMv Q6h QaM QQ Qac QdF Qaj Q2T Qaf Qaq QJ QbK QY QN Qak.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target YdbE[]move=Some receiver_balance_suffix/\ YdbE receiver_balance_suffix=true/\YJ receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QbMt QajR Qby Qae Qad QcK Qf2.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeU(strlit "acct_copy")=true/\YeU(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qji Qab.
Local Opaque Yi.
Theorem Yihg {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) -> (forall p args,YJ p getter args ->YcR move en R p getter args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(Yhh _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(YdbM en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydbq en pre R M Init Same Read At)as Before.
destruct(Ydbr en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yftd u y h v Mx Ptr Al Max Body)as Frame.
destruct(Y9k u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Receiver.Yihf s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(reached_trans _ _ _ _ _ _ Found At)). }
destruct(Ykq _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qcb6.
Module QSE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import ProtectedGlobal.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QAm QsP QZx Qas Qby.
Import Qx7.
Lemma live_placed_at_open(s t:S)bs hp top world item:table_heap_frame s t hp top ->w2n bs<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yay s world item ->Ycm s world bs ->Yay t world item/\Ycm t world bs.
Proof.
intros Frame Bound W(h&Ptr&A&Cap&Low&Ready)Place.
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(placed_cache_frame s t hp top hp bs world item Frame(N.le_refl _)W Ready Place Bound)as(New&Placed).
split;[|exact Placed].
destruct Frame as[Before After Align Bounds Bs Ts D B Keep].
exists top;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(Yjd s t hp top world item Ready(proj1 Bounds)W D B _).
intros b len a Reg Cell;apply Keep.
pose proof(Yl7 s hp world item Low Ready b len Reg);unfold YD in Cell;lia.
Qed.
Theorem packet_cache_open(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet:table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Frame W(world&item&Gaps&Place&Live&Journal&Group) (w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(live_placed_at_open s t bs hp top world item Frame ltac:(lia)W Live Place)as(New&P).
destruct(live_placed_at_open s t bs hp top w q Frame ltac:(lia)W L Placed)as(NewQ&PQ).
split.
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(YuI s t bs tx msg fence first _ hp top Group Frame))))).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart(YuI s t bs tx msg fence first _ hp top Tables Frame)))))))).
Qed.
End QSE.
Module Qcb7.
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
Import Qas Qat Qp9 Qau QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QaE QiN QdO QcG Qab QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM QbZ QcD Qml QnY Qhe Qhr Qx9 QAm Qe5 Qcw Qag Qdv QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Theorem transfer_leaf_cache input ctxt s0 k lower p(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p s ->lower<=clock t -> ((p=commit/\YbC s log) \/ (p=getter/\wrapper_packet_origin start lower getter s msg packet)) ->mapped s ->Ya s(strlit "addr")key ->Ycg 20 owns key ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Live s ->commit_rows t tx fence/\Live t.
Proof.
intros D Start U P Root Time Kind M Addr(KeyFit&Query)Owned Room(BL&LB&BA&AT&AF)Rows Run((Tables&Catalog) & (w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=YnU w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yi6 s bs tx msg fence first owns _ Tables(Yi6 s bs tx msg fence first X other Group Extra)). }
assert(Q:Ycg 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b&len&O&C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YD b len a/\ ~(w2n log<=w2n a<w2n log+YP)).
assert(Sub:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len).
{ intros b len[B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len/\YD b len a).
{ intros a(_&b&len&O&C&_);exists b,len;auto. }
assert(Post:commit_rows t tx fence/\ YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\ forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> &J&Cap)|(-> &Origin)].
- exact(Yfr6 s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret M Addr Q Sub Room(fun a Seen=>or_intror(Cover a Seen))ltac:(intros a(_&_&_&_&_&Outside);exact Outside)BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap(conj Full Catalog)Rows Run).
- destruct Work as(Front&_&_&nib&Nib&Early).
assert(Order:Ybe start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w D U P Order Front ltac:(lia)ltac:(lia)ltac:(lia)Origin Root(fun a Watch=>proj1 Watch)Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret(or_intror(or_introl eq_refl))nonce_getter_checked D U P Order Front ltac:(lia)Origin Root Run Time Room Cover Sub(ex_intro _ key(conj Addr Q))Updates(conj Full Catalog)Rows). }
destruct Post as(Next& (New&Cat) &Keep).
split;[exact Next|].
pose proof New as(top&_&_&_&After&Al&Limit&_).
destruct(Yie p s t(w2n h)ret(proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity) (ex_intro _ h(conj H(conj(N.le_refl _)Max)))Run)as(top' &Ptr&Grow&_).
unfold Yn in After;rewrite After in Ptr;injection Ptr as<-.
assert(Stable:Ycm t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t w bs lo hi(Yo item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:Yay t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yjd s t h top w item Ready Grow(Yao _ _(proj1 ws_pointer_after_init) (p,s) (proj1 M)ltac:(destruct Kind as[(-> &_)|(-> &_)];reflexivity)_ _ Run)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YuG s h item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YD in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(Yen t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)|exact Cat]|split].
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yen t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yen t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End Qcb7.
Module Qcb8.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby QQ QN QT Qap.
Open Scope N_scope.
Import QcG Qaj QbN4 Qab QaU Qaq QcK QJ Qaf QY Qf2 QdF Qak Qac Qae Qad QU.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example YhpX:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeU(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Import Qcb6 QSE Qx9 Q0T QAm Qca QdI.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcb7 QbMu Q1B QcHe Qdv QbM2 QkY Qai Qek Qw2 Qas QG.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Strong s:=(commit_rows s tx fence/\Live s).
Definition move_seed(s:S):=commit_rows s tx fence/\ exists sender recipient,Ya s(strlit "sender")sender/\Ya s(strlit "recipient")recipient/\ Ycg 20 owns sender/\Ycg 20 owns recipient.
Theorem transfer_seed_return input ctxt s0 k(en t:S)lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet -> (forall s,reached move en commit s ->YbC s log) ->YbW bs tx log bo arr floor ->mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init(Rows&sender&recipient&Sender&Recipient&QS&QR).
set(R:=fun x:S=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu(Initial&Ru&Cold&Cache)Frame W Names Ix.
split.
{ destruct Cold as(world&item&_&_&_&_&Tables).
exact(YRq u v bs tx msg fence first _ h top Tables(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))Frame Initial). }
split;[exact(YhJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(YaP _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YLI en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YId en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
assert(Route:(b=commit/\YbC u log) \/ (b=getter/\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl(Journal _ At))].
destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower b u v key value D Start U P(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)Route(path_mapped _ _ _ _ M At)Addr Operand Owned Room Geo(proj1 State)Ex(proj2 State))as End.
apply(Intro v(YI _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(Yihg en t R ret M(Intro en M(conj Rows Init))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj2 YhpX)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 YhpX)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
Definition move_seeds(p:S)lower:=forall site x args ls rt v y,reached prologue p site x ->YJ site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args move ls rt ->reached prologue p move(set_locals ls(dec_clock x)) ->evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Live(set_locals ls(dec_clock x)) ->move_seed(set_locals ls(dec_clock x)).
Lemma move_writer_from_seeds input ctxt s0 k(p:S)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet -> (forall s,reached prologue p commit s ->YbC s log) ->YbW bs tx log bo arr floor ->mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->move_seeds p lower ->YWO Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(B:b=move)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x y(strlit "move_ether")args move ls rt r C ltac:(vm_compute;reflexivity)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move(set_locals ls(dec_clock x))msg packet).
{ destruct Origin as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P(reached_trans _ _ _ _ _ _ Root Visit)O(fun s Path=>Journal s(reached_trans _ _ _ _ _ _ Visit Path))Geo(path_mapped _ _ _ _ Mp Visit)Owned Room Run Time Init(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End Qcb8.
Module QJm.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qas QZ QT QcK Qil Qaa Qap QiK Qbk QaG QQ Qac Qbr Qek Q44 QJ QcHd Qab Qcb4 Q7P QcG QkY QcHe QcHf QN Qae Qby.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qx9 Qcb8 Qw2 QbM2 Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Definition transfer_fields(s:S)msg tx fence frame owns:=commit_rows s tx fence/\Yl s frame 112=Word msg/\ (exists src,Yl s msg 16=Word src/\Ycg 20 owns src) /\ (exists dst,Yl s msg 32=Word dst/\Ycg 20 owns dst).
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma transfer_fields_move(p:S)child lower:mapped p ->YF p child ->YH child ->Live p ->transfer_fields p msg tx fence child owns ->move_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p lower.
Proof.
intros Mp Ap Fr(RegP& (world&item&_&_&_&_&Tables) &_) (Rows&LinkP& (src&From&QS) &dst&Dst&QD)site x args ls rt v y Caller Here Enter At Run Time Init.
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycr p child 112 Mp Fr ltac:(lia)eq_refl)).
destruct(Yhpa p x site args move ls rt child msg src dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(_&Sender&Recipient).
set(en:=set_locals ls(dec_clock x)).
split;[|exists src,dst;auto].
pose proof(proj1 RegP)as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(Ydb4 p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
exact(YRq p en bs tx msg fence first _ h h Tables(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))F Rows).
Qed.
Lemma transfer_fields_launch(post launch p:S)hp child:Live post ->table_heap_frame post launch hp hp ->Yj p=Yj launch ->Yl p child 112=Yl post child 112 ->transfer_fields post msg tx fence child owns ->transfer_fields p msg tx fence child owns.
Proof.
intros(_& (world&item&_&_&_&_&Tables) &_)HF Eq Link(Rows&Msg& (src&From&QS) &dst&Dst&QD).
pose proof Tables as(h&_&_&_&Ptr&_&_&_&_&_&MF&FH&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ HF))as E;injection E as ->.
split.
- change(commit_rows(Yj p)tx fence);rewrite Eq.
exact(YRq post launch bs tx msg fence first _ hp hp Tables(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))HF Rows).
- split;[exact(eq_trans Link Msg)|].
assert(Keep:forall off,off<=32 ->Yl p msg off=Yl post msg off).
{ intros off Bound;rewrite(f_equal(fun z=>Yl z msg off)Eq:Yl p msg off=Yl launch msg off).
unfold Yl;apply(table_older_words _ _ _ _ HF);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exists src;rewrite Keep by lia|exists dst;rewrite Keep by lia];auto.
Qed.
End Transfer.
End QJm.
Module Qcb9.
Import Qa0 Qat QaT Qae QxM Q2G QcF QbE QcC QbV Qa9 QcHe.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qas QZ QT QcK Qil Qaa Qap QiK QJ Qab Qcb4 Qcb5 Q7P QcG QkY QcHe QcHf QN Qae Qby.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qx9 Qcb8 QbM2 QaR Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QcHe QJm.
Lemma Yihh(s t:S)bs tx msg fence first owns h top i:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn s h ->Yn t top ->w2n h<=w2n top ->i<=168 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Own Ptr Top Span Off D B Ts Keep(Storage&bound&Hb&Seed).
destruct R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_&_&_&Tx&_&Gr&_).
unfold Yn in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
split.
{ refine(YFx s t tx fence Storage D Ts _);intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
exists top;split;[exact Top|refine(Yhpb t tx h top _ Span)].
apply(YYF s t tx h Seed D B).
- unfold Yl;apply Keep;[|intros E;apply(f_equal w2n)in E];repeat rewrite Yq in*by(pose proof(w2n_lt h);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Yxp tx_rows)by(unfold Yxp,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Yba s h h q r Rq(YaQ s h r Ready)).
change(Yl s tx 16=Word(Yo q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydw s h r b len Ready Seg)as(L&H).
apply Keep;[lia|intros E;apply(f_equal w2n)in E;destruct Separation;lia].
Qed.
Theorem YwO(s t:S)bs tx msg fence first owns h top i frame(reg:word 64->N->Prop):Y7 s bs tx msg fence first reg ->reg fence(w2n first-w2n fence) ->Yn s h ->Yn t top ->w2n h<=w2n top ->i<=168 ->i<>16 ->i<>32 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->Yl t frame 112=Yl s frame 112 ->transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros R Own Ptr Top Span Off S16 S32 D B Ts Keep Link(Q&L&Src&Dst).
split;[exact(Yihh s t bs tx msg fence first reg h top i R Own Ptr Top Span Off D B Ts Keep Q)|].
destruct R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Eq:forall j,j<=168 ->j<>i ->Yl t msg j=Yl s msg j).
{ intros j Range Diff;unfold Yl;apply Keep;[|intros E;apply(f_equal w2n)in E];repeat rewrite Yq in*by(pose proof(w2n_lt h);lia);lia. }
rewrite Link,(Eq 16 ltac:(lia)ltac:(lia)),(Eq 32 ltac:(lia)ltac:(lia));auto.
Qed.
End Qcb9.
Module QGS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch QsQ QcK Qaa Qap QaG Qht QaV QQ QaH Qdg Qgk QAi Qac Qaq QJ QaU QbK QtS QfO QkY QfF QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcDG Qcb3 Qcb9 QJm QsP QAm Qx9.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Definition depth_data(s:S):= (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA s msg) /\ (Yow s bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start s bs arr tx msg fence first packet) /\ transfer_fields s msg tx fence ev addresses.
Lemma depth_data_live(s:S):depth_data s ->live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start s/\ transfer_fields s msg tx fence ev addresses.
Proof.
intros(((Gr&hp&parts&records&zones&old&fresh&index&H&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX) &_) &Cache&Fields).
split;[split;[split;[exact Gr|]|exact Cache]|exact Fields].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
Lemma depth_data_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_data s ->depth_data t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep((Gr&Ix) & (Cold&Cache) &Fields).
pose proof(proj1 Gr)as(hp&old&fresh&warm&Ptr&Al&Max&_&_&_&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros;apply Keep;[assumption|lia]).
split.
- exact(YIH s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Ms Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)Gl)Dom Byte W).
- split.
+refine(packet_cache_message_write start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom Byte W Cold Cache);intros;now rewrite Gl.
+refine(YwO s t bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ W _ Fields);[now rewrite Gl|].
destruct Rec as(_&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold Yl;apply Keep;[intros E;apply(f_equal w2n)in E;repeat rewrite Yq in E by lia;lia|rewrite Yq by lia;lia].
Qed.
Theorem depth_data_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->depth_data en ->owns fence(w2n first-w2n fence) ->evaluate(Ya4,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_data call ->depth_data y) ->depth_data z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yez Ya4 en depth_data Ya4).
{ refine(Yhhg en ev msg depth_data M A R C(proj1(proj2(proj2(proj2 Seed)))) (fun s t=>depth_data_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(Ybz Ya4 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_data_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End QGS.
Module QUS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw3 Qaj Qab Qaq Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H Qb4S QGS QcDR Qcb9 Qcb3 QG Qap Qaa QcK QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_data_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_data_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->Yzw f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_data_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yzw in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YepW x z f args body ls rt r P lower YuS account_leaf 5 M _ _ _ Non(YepY f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as((Gr&Ix) & (Cold&Cache) &Fields).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
+exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End QUS.
Module QcbA.
Import Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ Qbh QhA Qs2 Qau Qat Qa0 QcF QZ Qa9 Qaa QaT QU QbE QaQ.
Import lemmas.
Import Qbh Qs2 Qbm.
Import Q0I QxM Qdr.
Import pan_commonProps.
Import Qb3o Q2G Qb4Z Qb4Y QDU QcC.
Definition YCi(side:option bool):=match side with Some true=>block_rows++[YaL]|Some false=>tx_rows|None=>message_access_rows end.
Definition YM9(side:option bool)(bs tx msg:word 64):=match side with Some true=>bs|Some false=>tx|None=>msg end.
Theorem Yihi {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret peer j kept prior:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) ->List.nth_error tx_rows j=Some peer ->(match in_block with Some false=>row<>peer|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->Yl s tx(record_offset peer)=Word(Yo kept) ->Ybl s prior kept ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall b len a,YV kept b len ->YD b len a ->memory t a=memory s a.
Proof.
destruct in_block as[b|].
{ destruct b;[exact(YenP s t bs tx msg fence first owns true row dst key value ret peer j kept prior)|exact(YenP s t bs tx msg fence first owns false row dst key value ret peer j kept prior)]. }
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Index Different Slot Field Kept M T K V Run.
destruct(Ybv s tx _ fresh peer Tx(List.nth_error_In _ _ Index))as(xs&q&ys&Eq& (_&Sl) &_&Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(Yba s hp prior q kept(proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
destruct(Ybv s msg _ warm row Warm Member)as(pre&target&post&U& (_&Cell) &_).
cbn[YM9]in Slot;rewrite Slot in Cell;injection Cell as E;subst dst.
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;right;rewrite U;apply in_elt).
assert(Distinct:Yo target<>Yo q).
{ rewrite U,app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yo((old++fresh)++pre))(map Yo post)(Yo target)ND).
rewrite<-map_app,Same;apply in_map;apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt. }
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.
intros b len a Seg Cell.
destruct Rq as(Base&Width&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L&Len&Hi).
exact(Ylk s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi(proj1(YfV _ _)(proj2 Gr target q It Iq Distinct)_ _ Seg)Cell).
Qed.
Theorem Yihj {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) -> (match in_block with Some false=>record_offset row<>32|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->storage_before s tx fence ->Yl t tx 32=Yl s tx 32 ->storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run(tab&TxName& (Dom&Field) &Root&Below&End)Preserve.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv s tx _ fresh peer Tx InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(Yihi s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yl s tx 32=Word(Yo q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(Yo q);split;[rewrite(YEl s t ret M Run)by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold YeB,Yl in*.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem Yihk {F}(s t:state 64 F)bs tx msg fence first owns bound(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) -> (match in_block with Some false=>row<>Yxp|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YSC s tx bound ->Yl t tx 16=Yl s tx 16 ->YSC t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YYF s t tx bound Seed D B Field);intros item Cell Ready.
exact(Yihi s t bs tx msg fence first owns in_block row dst key value ret Yxp 1%nat item bound R Member eq_refl Diff Slot Cell(YaQ s bound item Ready)M T K V Run).
Qed.
Theorem Yihl {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a).
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T K V Run.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\Yo target=dst).
{ destruct in_block as[[]|];cbn[YM9]in Slot.
- destruct(Ybv s bs _ old row Block Member)as(pre&target&post&U& (_&Cell) &_).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite U;apply in_elt|auto].
- destruct(Ybv s tx _ fresh row Tx Member)as(pre&target&post&U& (_&Cell) &_).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite U;apply in_elt|auto].
- destruct(Ybv s msg _ warm row Warm Member)as(pre&target&post&U& (_&Cell) &_).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;right;rewrite U;apply in_elt|auto]. }
destruct Selected as(target&It& <-).
destruct(proj1 Gr target It)as(Ready&Avoid);split.
- intros b len a O C;destruct(Bounds b len O)as(L&Size&Hi).
exact(Ylk s t hp target key value ret Ready Ptr Max M T K V Run b len a L Size Hi(proj1(YfV _ _)Avoid b len O)C).
- exact(YOh s t hp target key value ret Ready Ptr Max M T K V Run).
Qed.
End QcbA.
Module QcbB.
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
Import Qas Qat Qau QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO QcG Q2G Qab QJX QJs Qb3 Qaa Qad.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ QcD Qml QnY Qhe Qhr Qx9 QAm Qe5 Qcw Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QaR QfO Qht QaD Qau Qae Qb3 Qas Qaa QZ QcG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU Qae.
Import QGS QJm Qcb9 Q2G Qa9 Qap Qad QUS QcbA Qb4Y.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Theorem mark_data(s t:S)side row dst key value ret:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->List.In row(YCi side) -> (match side with Some false=>record_offset row<>32/\row<>Yxp|_=>True end) ->Yl s(YM9 side bs tx msg)(record_offset row)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Scan s R ->Scan t R) ->P s ->P t.
Proof.
intros M Rec Sub Member Diff MarkSlot T K V Run Post(((Tables&Cat) &Ix) & ((w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)) & ((Storage&bound&Hb&Acct) &Link&Src&Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=YnU w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yi6 s bs tx msg fence first owns _ Tables(Yi6 s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&Bind&_&Gr&_).
destruct(Post R(fun _ _ O=>or_introl O)(conj(conj Full Cat)Ix))as((New&Catalog) &Sep).
destruct(Yihl s t bs tx msg fence first R side row dst key value ret Full Member MarkSlot M T K V Run)as(Keep&High).
split;[split;[exact(conj(Yen t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)Catalog)|exact Sep]|].
split.
- destruct Live0 as(h0&H&Al&Cap&From&Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Span&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof New as(top&_&_&_&After&Aligned&Limit&_).
destruct(Yie(Yh guestFn_htab_set)s t(w2n h)ret(proj1 M)eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(top' &Pt&Grow&_).
unfold Yn in After;rewrite After in Pt;injection Pt as<-.
assert(Stable:Ycm t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t w bs lo hi(Yo item)Forest Eq Span).
intros a Low HighA;apply(Keep(n2w 88)(w2n bs+80-88));[right;left;left;apply Ylb|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in From;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:Yay t w item).
{ exists top;refine(conj After(conj Aligned(conj Limit(conj From _)))).
refine(Yjd s t h top w item Ready Grow(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)Dom Byte _).
intros b len a Reg C;apply(Keep b len);[right;left;now right|exact C]. }
split.
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yen t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yen t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
- assert(Tx:forall j,j+8<=72 ->Yl t tx j=Yl s tx j).
{ intros j J;unfold Yl;apply(Keep tx 72);[left;apply Sub;left;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(Msg:forall j,j+8<=176 ->Yl t msg j=Yl s msg j).
{ intros j J;unfold Yl;apply(Keep fence(w2n first-w2n fence));[left;apply Sub;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
+split.
*exact(Yihj s t bs tx msg fence first R side row dst key value ret Full Member ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Storage(Tx 32 ltac:(lia))).
*pose proof New as(top&_&_&_&After&_);exists top;split;[exact After|].
apply(YRg t bs tx msg fence first R bound top New After).
exact(Yihk s t bs tx msg fence first R bound side row dst key value ret Full Member ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Acct(Tx 16 ltac:(lia))).
+split.
*unfold Yl;rewrite High;[exact Link|].
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*rewrite(Msg 16 ltac:(lia)),(Msg 32 ltac:(lia));auto.
Qed.
End Storage.
End QcbB.
Module QcbC.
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
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv Qmu QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QJq QlO QeX Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q8w QfO Qw6 Qek QeX QY3 Qht Qb3p QbLM Qk3 QbLN QbLO QbLP.
Theorem Yihm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yl s msg 152=Word dst -> (forall h target,Yn s h ->Ybl s h target ->Yo target=dst ->YaB s h target) ->Ycg 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\YbA t msg) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros(RunTables&Catalog)Index Bo To Fence Slot Strong Query M T K V Run.
destruct(YfpX s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final&Frame).
split;[|exact Frame].
set(extra:=fun(top:word 64)parts records zones=>YcP parts records zones packet bytes/\YC0 t top parts records zones msg).
assert(After:YXx t bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h ps rs zs=>extra h ps rs zs/\YbA t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YEl s t ret M Run(Yag false)ltac:(cbn;tauto))as Global.
refine(YfpW s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep(Packet&Heat).
destruct(Yfpa s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx(fun r I=>proj1(proj1 Group r I)))as(Bounds&warm&Bind&Unique&Gr).
set(ext:=YfpZ owns msg old fresh index)in*.
assert(Q:Ycg 20 ext key).
{ destruct Query as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct RunTables as(h&os&fs&ws&H&A&Max&_);unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(YfpY s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))Q M T K V Run)as(top&later&Grow&Step&EndDir&Heated&BoundRows&NewGroup&Keep).
exists top,(YxX parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r& [->|I] &Piece)]].
+now left.
+now left.
+right;right;now left.
+right;right;right;exists r;auto.
- split;[exact(conj(proj1(YeZN s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|].
refine(Yenb t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+now rewrite Global.
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h&ps&rs&zs&old&fresh&index&H&D&B&Tx&Group&Rdy&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heated&IX) &Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End QcbC.
Module QcbD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QaO0.
Import alignment.
Import QaT Qa9 QwX QgR QaJ Qat.
Lemma Yihn {F}(s:state 64 F)hp tab size stride arrays:Y0I s hp tab size stride arrays ->Yl s tab 72=Word(n2w 0) ->Y2z s hp tab size stride arrays.
Proof.
intros(Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Balance&Range&Bounded&Shape)Zero.
assert(Empty:slots=[]).
{ destruct slots as[|slot rest];[reflexivity|].
destruct Pool as((_&H) &_&Valid&_);change(Yl s tab 72=Word slot)in H.
rewrite Zero in H;injection H as<-;inversion Valid as[|i xs(Positive&_)Rest];subst.
change(0<w2n(n2w 0:word 64)<w2n next)in Positive;change(0<0<w2n next)in Positive;lia. }
subst slots;unfold YuK in Balance;cbn[length N.of_nat]in Balance;rewrite N.add_0_r in Balance.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(-> &Root&_)|(Positive&root&tag&Routed)].
- change(w2n next=1)in Balance.
assert(E:next=n2w 1)by(rewrite<-(n2w_w2n next),Balance;reflexivity).
subst next;left;exact(conj Lay(conj Head Root)).
- assert(Ne:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Ne in Balance.
right;exists pos,next;split;[|exact(conj Range Balance)].
split;[exact(conj Lay Head)|exists root,live,tag;auto].
Qed.
Theorem Yiho {F}(s:state 64 F)hp row:Ybl s hp row ->Yl s(Yo row)72=Word(n2w 0) ->YaB s hp row.
Proof.
intros(L&Width&Wide&Live)Zero;exact(conj L(conj Width(conj Wide(Yihn _ _ _ _ _ _ Live Zero)))).
Qed.
End QcbD.
Module QYy.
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
Import Qas Qat QfS Qae QaJ QaD QaT Qa9 QU QQ QN QT QJ QaQ QiN QdO QcG Qab QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QaD Qae Qb3 Qas QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae.
Import QGS QJm Qcb9 Qa9 Qap QUS.
Import extra.
Import QaT Qat QhA QbKy QcbB QcbC QaJ QcbD QLH.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_body_data(call z:S)dst actual v: (forall b len,base b len ->owns b len) ->YH ev ->mapped call ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,call)=(Some(panSem.Return v),z) ->P call ->YAt call msg dst ->Ycg 20 owns actual ->P z.
Proof.
intros Sub Rec M D K V Eval Seed(Bind&Free) (Fit&Query).
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z None(Build_record_table 152 20 24 4)dst actual(n2w 1)v M Rec Sub ltac:(left;reflexivity)I Bind D K V Eval _ Seed).
intros R Inc((Old&Cat) &Sep).
assert(Strong:forall hp row,Yn call hp ->Ybl call hp row ->Yo row=dst ->YaB call hp row).
{ intros hp row Ptr Ready Name;apply(Yiho call hp row Ready);now rewrite Name. }
assert(Q:Ycg 20 R actual).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b&len&O&C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(Yihm call z bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first dst actual(n2w 1)v R(conj Old Cat)Sep ltac:(apply Inc,Sub;left;left;left;left;auto)ltac:(apply Inc,Sub;left;left;right;auto)ltac:(apply Inc,Sub;left;right;auto)Bind Strong Q M D K V Eval)as(((New&Catalog) &Ix) &_).
exact(conj(conj New Catalog)Ix).
Qed.
End Storage.
End QYy.
Module QXH.
Import QRU QbL2 Qb3z QbAw Qb3 QkM Qbe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QZa QaV Qbf Qaj Qdb Qdx QbK QZJ Qch Qap QaK QaO Qam QZ QU Qcu Qag QJ Qaq Qac QQ QbI QG QN QT QdV Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import QtS QaR QkY QfA Qig QFM Q4m Qb3x QcK QdF Qb12 Qmv Qae QyU Qb3y Qbf QbRb QT QHK Qw3 QbI QaG QQ Qac QJ Qaj Qdx QN Ql3 Qak.
Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import QGS Qcb9 Qcb3 QRj QAm QaU.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation Live R:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Definition dispatch_phase(en:S) (R:word 64->N->Prop)site f x:= (R=owns/\Y5c site f=true) \/ (exists key top mid,R=Yai owns key top/\YPE site f=true/\ reached YaN en YlD mid/\reached YlD mid site x/\ Ya mid(strlit "daddr")key/\aligned 3 key/\w2n key+24<=w2n top/\Yfoa mid ev msg).
Theorem phased_dispatch_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaN,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaN en YBa gate ->P gate ->Yfoc gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase en R site f x ->Yzw f=true ->f<>strlit "memcpy" ->YJ site f args ->reached YaN en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2 Initial))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses s t Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->Live R t).
{ intros R Reg s t Ms((Gr&Ix) & (Cold&Cache) &Fields)hp top i Hi AA AK A B Ptr Top Al Span Keys Dom Byte Keep L.
split.
- exact(Yene s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YwO s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaN en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase en R site f x) -> (forall q,extra q=true ->Yez root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yeoa q)(fun q f=>outside_copy f&&mark q f)root=true ->Yez root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(YeoG root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdJ no_reads Yh3 q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1 Prior)))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRn _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRm en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))a).
-- unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1 Prior)))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRt _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(YtE s t _ _(ev+n2w i)%w scratchStart Ms(YdQ s _ ev i SiteEv)ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(YdQ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Prior)))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb3 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcD x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(YejW x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yac h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(YmB h nb)ltac:(pose proof(Fit Max);lia)_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbS2 f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(Yh0 body(set_locals ls(dec_clock x))a(proj1 Mx) (YbS1 x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(Yh0 body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YUW x _ _ _ _ _ ev _(proj1 Mx)Cur(Y1L ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(Ybz YaN en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yez YaN en P YBa).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1 Prior)))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(YeoE s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yac h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(YmB _ _)ltac:(lia)_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yl;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yac h(n2w 24))in*.
set(R:=Yai owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y4d s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1 Prior)))Ptr Top(YmB _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as(((_&Cat) &Sep) &Rest);exact(conj(conj(conj Expanded Cat)Sep)Rest). }
assert(Copied:Yfoa mid ev msg).
{ exact(Yfod s mid ev msg bs tx fence first h owns(proj1(proj1(proj1 Prior)))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached YlD mid site x ->YPE site f=true ->dispatch_phase en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid YlD(fun _=>false)YPE(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as(((Rt&Cat) &Sep) &Rest).
exact(conj(conj(conj(Yen last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest). }
assert(Plan:Yez YaN en P YaN).
{ refine(Check owns en YaN copy_leaf Y5c Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End QXH.
Module QZy.
Import QbL2 QFM Qcu QaG Qbr Qw3 QbKw QbL4 QRx QEs Qb40 QRj QXH Qig Qaca QbL1 QYy Qaq.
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
Import Qas Qat Qa0 QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QG QT QN QU QQ QJ Qr5 Qcd Qaq QaH QfF QkY QcK QkM Qak QdF QfO Qht QaD QfA Qb3 Qas QZ Qac QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU.
Import QGS QJm Qcb9 Qa9 Qap QUS QDI Qaq QcbA Qb4Y Qa0 Qbm.
Import extra.
Import Qdt QaT Qat QhA QDI Qa0 Qbm Qag QbKy QbKv QcbB.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem code_mark_data x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(YlP transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&_).
destruct(YCt x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z(Some false) (Build_record_table 40 52 56 8)dst actual(n2w 1)v Mx Rec Sub ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(split;discriminate)Slot Dst Key Val Eval _ Seed).
intros R Inc Scan.
exact(proj1(YfoP start x z _ ls rt _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R(fun b len Own=>Inc b len(Sub b len Own))M At KeyAt En Eval Flow Scan)).
Qed.
Theorem address_mark_data x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=QhA.Yt1 \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Ycg 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros Sub Rec M Cases(key&Name&Fit&Query)En call Eval Flow Seed.
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg in scan call ->scan z).
{ intros R Inc scan((Old&Cat) &Sep).
assert(Q:Ycg 20 R key).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b&len&O&C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(YfoJ x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R(fun b len Own=>Inc b len(Sub b len Own))M Cases(ex_intro _ key(conj Name Q))En Eval Flow(conj(conj Old Cat)Sep))as(((New&Catalog) &Ix) &_).
exact(conj(conj New Catalog)Ix). }
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YCt x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z(Some false) (Build_record_table 8 20 24 32)dst actual(n2w 1)v M Rec Sub ltac:(left;reflexivity)ltac:(split;discriminate)Slot D K V Eval Post Seed).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses call z(Some true)YaL dst actual(n2w 1)v M Rec Sub ltac:(apply in_or_app;right;now left)I Slot D K V Eval Post Seed).
Qed.
Theorem read_phase_query(en u a:S)q f args p ls rt tab:mapped en ->YF en ev ->YH ev ->Yl en ev 112=Word msg ->Ytl en msg bs ->dispatch_phase msg addresses ev en owns q f u -> (forall b len,base b len ->owns b len) ->Yzw f=true ->f<>strlit "compute_jumpdests" ->YJ q f args ->reached YaN en q u ->QJ.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(YlP tab)a -> (tab=QhA.Yt1 \/tab=block_reads) ->exists key,Ya a(strlit "addr")key/\Ycg 20 owns key.
Proof.
intros M A Rec Link Cells[(_&Outer)|(key&top&mid&Ext&Mark&Path&At&Word&Al&Size&_)]Sub Writer Other Here V Enter Inside Read.
- assert(Dom:memaddrs en(ev+n2w 112)%w)by(apply(Ycr en ev _ M Rec);[lia|reflexivity]).
pose proof(Yfoh en u ev msg bs q f args(proj1 M)A Dom Link Cells V Here)as Cold.
change(Yeoe q=false)in Cold;unfold Y5c in Outer;rewrite Writer,Cold in Outer.
destruct(bool_decide(f=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
assert(Primary:Y19 q=true)by(destruct(Y19 q);auto;discriminate).
destruct(YfoM en u a ev msg bs q f args p ls rt tab(proj1 M)A Dom Link Cells V Here Primary Enter Inside Read)as(key&Named&Lo&Hi).
exists key;split;[exact Named|refine(YfoI bs key owns _ Lo Hi)].
apply Sub;left;apply Ylb.
- rewrite Ext;exists key;exact(Yfow mid u a q f args p ls rt key top addresses tab(proj1(path_mapped _ _ _ _ M Path))Al Size Word At Writer Mark Here Enter Inside Read).
Qed.
Theorem warm_phase_data(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->Yzw(strlit "warm_address")=true ->YJ q(strlit "warm_address")args ->reached YaN en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfox q _ args W Outer Here eq_refl). }
unfold YPE in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfov q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfou q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(YfoY mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)T K Val Exec Old _ _).
+assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfob mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot).
+rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(Ytv key top addresses Al Size)].
Qed.
End Storage.
End QZy.
Module QcbE.
Import QfF Qaj.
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
Import Qas Qat QfS Qae QaD QaT Qa9 QY QN QT Qaf QJ QZ QaQ QiN QdO QcG Qab QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC QkM Qhr Qx9 QAm Qcw Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QdZ Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QJ Qaf Qae Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ QhW Qh9 QY Qbo.
Import panProps.
Import QkM.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Qb4Y Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import QGS QJm Qcb1 QbA6 Qb47 Qig QbJ0 QaEz Qgk Qdg Qap QcHe Qb4Y Qaa QdZ.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_data input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN en ->reached YaN en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaX r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y6O s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybe(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
pose proof(Y9i input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkW s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
- split;[exact Grt|].
refine(Yeol input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yen s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YXJ s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YRg t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YHk _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf4e input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End QcbE.
Module QcbF.
Import Qaq.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas QcC QcF Qat Qa0 Qau QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QZ QaQ QaR QiN QdO QbE QcG QGI Q2G Qac Qab Qb4Z QJX QJs QxM Qb3 Qaa.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM QbZ QcD Qml QnY Qhe Qx9 QAm Qe5 QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qaq Qio QaH QfF QkY QcK Qazf Qb45 QkM QfK Qba Qeu Qak QdF QaR QfO QaD Qau Qae QfA Qb3 Qas Qaa QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qau Qat QaT Qae QxM QcF QbE QcC.
Import QGS QJm Qcb9 Qazf Qb45 Qba Q2G Qa9 Qap QKM QUS Q2H QDI Qaq Qbo Qc7.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem storage_data(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros M Rec Sub Early Tx G D B W(((Tables&Cat) &Ix) & ((w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)) & ((Storage&bound&Hb&Acct) &Link&Src&Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=YnU w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yi6 s bs tx msg fence first owns _ Tables(Yi6 s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&Bind&_&Gr&_).
set(key:=YE bs)in*;assert(Low:w2n bs+80<=w2n key)by(apply Yk3;lia).
assert(O:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Ord:Yaj bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
assert(Frame:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R).
{ exact(YeZX s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R key 52 M(conj Full Cat) (or_intror(conj eq_refl(conj eq_refl Size)))Low ltac:(lia) (or_introl O)G D B W). }
destruct Frame as(New&NewCat).
split.
- split.
+exact(conj(Yen t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)NewCat).
+refine(Yeoj s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix Ord Size G D B W).
exact(conj(Yen s bs tx msg fence first owns _ Sub Tables)Cat).
- split.
+destruct Live0 as(h0&H&Al&Cap&From&Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Span&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Stable:Ycm t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t w bs lo hi(Yo item)Forest Eq Span);intros;apply W;left;lia. }
assert(Cache:Yay t w item).
{ exists h;split;[unfold Yn;now rewrite G|].
refine(conj Al(conj Cap(conj From _))).
refine(Yjd s t h h w item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a Reg C;apply W;unfold YD in C.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg);[left|right];lia]. }
split.
*exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yen t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
*exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yen t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
+split.
*split.
-- refine(YFx s t tx fence Storage D ltac:(now rewrite G)_);intros;apply W;right;lia.
-- exists bound;split;[unfold Yn;now rewrite G|].
apply(YYF s t tx bound Acct D B).
++unfold Yl;apply W;right;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
++intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Yxp tx_rows)by(unfold Yxp,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx _ fs _ Bind Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++wm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Avoid).
assert(Same:q=r).
{ apply(Yba s h bound q r Rq(YaQ s bound r Ready)).
change(Yl s tx 16=Word(Yo q))in Field;congruence. }
subst q;apply W;destruct(Avoid _ _ _ _ O Seg);[right|left];lia.
*assert(Eq:forall a j,w2n tx<=w2n a ->w2n a+j<dimword 64 ->Yl t a j=Yl s a j).
{ intros;unfold Yl;apply W;right;rewrite Yq by lia;lia. }
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite(Eq ev 112 ltac:(lia)ltac:(lia)),(Eq msg 16 ltac:(lia)ltac:(lia)),(Eq msg 32 ltac:(lia)ltac:(lia));auto.
Qed.
Definition read_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_data_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->read_set_sites lower body call ->account_data_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
exact(storage_data en z M Rec Sub Early Tx G Dom B W Seed).
Qed.
End Storage.
End QcbF.
Module Q0q.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qa5r QaAM QaEt Qmx QJ QQ Qdx QkY QfA QtS Qae Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGS Qcb9 Qcb3 Qln Qig Qaq Qap QZ Qby.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap(en x z:S)site args body ls rt r:mapped en ->YgY en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaN en site x ->YJ site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow((Gr&Ix) & (Cold&Cache) &Fields).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbrH _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbVY x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y44 call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
- refine(YIH call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YwO call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yl;apply Keep;right;lia.
Qed.
End Dispatch.
End Q0q.
Module QVV.
Import Qaj.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaD Qas QZ QT QcK Qil Qaa Qap QiK QJ Qab Qcb4 Q7P QcG QkY QcHe QcHf QN Qau Qae Qby.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qx9 Qcb8 QsP Qw2 QbM2 QaD QaR Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QJm Q2G QxM QJS QcH QbE Qb4Y Qae.
Import alignment.
Import lemmas.
Theorem Yihp(s en after:S)bs pl rows n bo arr tx log buf msg fence first packet stop h frame sender target(owns:word 64->N->Prop):Yow s bs pl rows n bo arr tx log buf msg fence first ->Yej7 s bs tx fence ->storage_before s tx fence ->Yl s msg 16=Word sender ->aligned 3 sender ->owns sender 24 ->Yl s msg 32=Word target ->sourceBase<=w2n target ->w2n target+20<=w2n bs -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->table_heap_frame s en packet stop ->Y7 en bs tx msg fence first owns ->table_heap_frame en after h h ->Yl after frame 112=Word msg ->transfer_fields after msg tx fence frame owns.
Proof.
intros(world&item&_&_&_&_&G)Cold Storage Sender Al Owned Dest Low High Sub Heap Tables HF Link.
pose proof(table_heap_before _ _ _ _ Heap)as Ptr.
assert(Rows:commit_rows s tx fence).
{ split;[exact Storage|exists packet;split;[exact Ptr|]].
exact(YRg s bs tx msg fence first _ fence packet G Ptr(YenN s bs tx fence Cold)). }
pose proof(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)as Prefix.
pose proof(YRq s en bs tx msg fence first _ packet stop G(or_introl Prefix)Heap Rows)as Next.
split;[exact(YRq en after bs tx msg fence first owns h h Tables(Sub _ _ Prefix)HF Next)|].
pose proof G as(h0&_&_&_&P&_&_&_&_&_&MG&FH&_).
pose proof(eq_trans(eq_sym P)Ptr)as E;injection E as ->.
pose proof Tables as(h1&_&_&_&P1&_&_&BT&_&_&MF&F1&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym P1)(table_heap_before _ _ _ _ HF))as E1;injection E1 as ->.
assert(Keep:forall off,off<=32 ->Yl after msg off=Yl s msg off).
{ intros off Bound;unfold Yl;rewrite(table_older_words _ _ _ _ HF);[apply(table_older_words _ _ _ _ Heap)|];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[exact Link|split].
- exists sender;rewrite Keep by lia;split;[exact Sender|].
pose proof(Fit sender 24 Owned);pose proof(w2n_lt h).
split;[lia|intros a(j&J& ->);exists sender,24;split;[exact Owned|]].
unfold YD;rewrite(YoW sender 20 j)by lia.
apply aligned_w2n in Al;change(N.pow 2 3)with 8 in Al.
pose proof(N.div_mod(w2n sender)8 ltac:(lia))as Dh;rewrite Al in Dh.
pose proof(N.div_mod(w2n sender+j)8 ltac:(lia));pose proof(N.mod_lt(w2n sender+j)8 ltac:(lia));lia.
- exists target;rewrite Keep by lia;split;[exact Dest|].
pose proof(w2n_lt tx);split;[lia|intros a A].
destruct(Yzg bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20 ltac:(unfold sourceBase in Low;lia)High ltac:(lia)a A)as(b&len&R&C).
exists b,len;exact(conj(Sub b len(or_introl R))C).
Qed.
Lemma Yihq(s t:S)bs tx msg fence first frame owns(extra:word 64->N->Prop):Y7 s bs tx msg fence first extra ->extra(n2w 88)(w2n bs+80-88) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros Group Prefix Same Dom Byte(Rows&Link&Src&Dst).
pose proof(f_equal fst Same:memory t=memory s)as Mem.
pose proof(f_equal snd Same:globals t=globals s)as Gl.
pose proof Group as(h&_&_&_&Ptr&A&Cap&_).
split.
- refine(YRq s t bs tx msg fence first extra h h Group Prefix _ Rows).
constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem].
- unfold Yl in*;rewrite Mem;auto.
Qed.
End QVV.
Module QcbG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QQ QJ QN Qah Qas Qap QdI Qab QY QG QDs Qil Qby QbfG QjF Q0S QiK Qaf QcK QdF Qca QcIV QdE QcIS Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yihr input ctxt s0 k p z r child rec floor lower bs pl rows n bo arr tx log builder msg fence first(a b:table_instance):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YH child ->scratchStart<=w2n floor ->Yhy p child floor ->evaluate(prologue,p)=(r,z) ->lower<=clock z -> (forall w,w2n floor<w2n w ->YxS p w) ->YhrP p lower child rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "emit_transfer_log").
Proof.
intros D start Root Fr Lo Fresh Run Time Protect site args x body ls rt v y Here At Enter Body Good Low Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(F:Yhy x child floor).
{ apply(YuF p x child floor Fr Fresh).
intros w Later.
refine(YZn input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u arg bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u arg bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root At))as C.
destruct(YcD x y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(Fn:body=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst body.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(YhrR input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b D M(reached_trans _ _ _ _ _ _ Root Visit)Fr Lo F(YgQ x(set_locals ls(dec_clock x))child rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Prev)Body).
Qed.
End QcbG.
Module QcbH.
Import QcaS QcZw Qev Qb5 QcG Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbfL Qxd QDs Qas Qag QcK Qap QaG QQ QJ Qfb QoQ QN QG Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbXb QbXd Qxd QbfG QDs QbfI Qas QT Qag QcK Qil Qaa Qap QiK QaG QQ Qac QjF QJ Qfb Qsv QoQ QN QG.
Open Scope N_scope.
Import QkF QiM Qat.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import Qby Qae Qad.
Theorem Yihs input ctxt s0 k(x y:S)child floor rv hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->Yhy x child floor ->Yn x hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->exists top,table_heap_frame x y hp top/\ (forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
Proof.
intros D start M Reach Fr Ev Lo Fresh Ptr Al Lim Run.
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgNP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Below.
refine(Y1s input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yh guestFn_emit_transfer_log,x) (proj1 Mx)Em _ _ Run)).
exists top;split.
- constructor;try assumption;apply All;cbn;tauto.
- intros name[<-|[<-|[<-|[]]]].
+apply All;cbn;tauto.
+refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
Qed.
End QcbH.
Module QY7.
Import Qj9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng QaV QaG SiteTracker QbF QY Qx4.
Import Qwz QVF QQi Qag Qca QiB QZ QT Qea Qap Qai QdI Qna Qaf QJ Qab Qck QN QG Qip Qil QiK QeW QQ Qah Qac Qj9 QiX QmD QjF QcS.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai QdF Qaf QJ QY QN QG QZ Qap QaG QdI QjF QcK QcS.
Import Parameters.
Import extra.
Import QeW Q17 Q0u QcK QyN QHK Qa7.
Import QdF QbES QbBM QbBJ QBR Qea Qq3 Qip QbBL Qai Qck QcS Qab QbF.
Import Qil SiteTracker.
Import Q0S QiK QjF QaG QQ Qdx QdI QG QJ Qaf QN QT QY QaV QVF Qap Qag QiX QZ Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qag Qap QG QJ Qaf QN QT QY Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF Qip QiK QGm Qat Qas QcJ QcbH Q0T QcaV Q0S Qj9 Qca QaV Qby Qae Qad Qb5 QcTQ QcTR.
Import HostMemory.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yiht input ctxt s0 k cut x en r fin ev rec(Reg:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->cut<=clock x ->reached QG.entry_call start Ycj x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->evaluate(prologue,en)=(r,fin) ->Yah r ->cut<=clock fin -> (forall s,Reg s ->exists hp,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall s t hp top,mapped s ->table_heap_frame s t hp top -> (forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->YWO Reg en cut(strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run Flow TimeFin Hp Heap.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&Raw&_).
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiQN input ctxt s0 k x cut D U P(YiC _ _ Setters) (proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
destruct(YiQP input ctxt s0 k x cut D U P(YiC _ _ Setters) (proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YxH;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhy en ev(rec+n2w 16)%w).
{ apply(YuF x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ydyb start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yl en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->YxS en cell).
{ intros cell Later.
destruct(classic(YiP en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(YazM en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Y6f en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->YeK(w2n w)(globals en) ->YxS en w).
{ exact(Raw x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:Yhy caller ev(rec+n2w 16)%w).
{ apply(YuF en caller ev _ Fr FreshEn).
intros w Later.
refine(YZn input ctxt s0 k en caller site w cut D Site _ _ Hit(ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(YN _ _ Ce _ _ Hit)as C.
assert(A:YF caller ev).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(YcD caller y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:body=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp&PtrH&Al&Cap).
destruct(Yihs input ctxt s0 k _ y ev(rec+n2w 16)%w rv hp D M Reach Fr A ltac:(lia)F PtrH Al Cap Body)as(top&Framed&Names).
exact(Heap _ _ hp top(path_mapped _ _ _ _ M Reach)Framed Names Init).
Qed.
End QY7.
Module QYz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QU Qaa Qap QaG QQ Qaw7 Qdg Qai QH4 QJ QAq QpW QaR QG Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yihu {F}(start h t:state 64 F)lower child msg rv bs tx fence first owns:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->owns fence(w2n first-w2n fence) ->Y7 h bs tx msg fence first owns ->Yav h ->Yav t.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat.
destruct(YeFC start h t lower child msg rv Yzh registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof Heat as(hp&old&fresh&warm&Ptr&Al&High&_&_&Low&MsgEnd&End&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yf2E h t bs tx msg fence first hp hp owns fence(w2n first-w2n fence)Heat Ptr Top(N.le_refl _) (N.le_refl _) (or_introl Region)_ _ Dom Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;apply Words.
+change(w2n hp<=scratchStart)in High;lia.
+intros ->;rewrite Yq in Off by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QYz.
Module QcbI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaD QfL Qb5 Qas QZ QU Qb3 Qk3 QQ Qkf QaH QbB Qac QJ Qab QcXy QkS Q7L Qdw QaR Qby Qcp QvB Qb3m QavW.
Open Scope N_scope.
Theorem Yihv {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,let more:=Yai owns packet stop in let Inv:=fun u=>Y7 u bs tx msg fence first more/\ YnC u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)in reached Ybk s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\table_heap_frame s en packet stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en/\ (Inv mid ->Inv t/\(Yav mid ->Yav t) /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeDz s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(YenC s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(YgR mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr&Cat).
destruct(Yen7 post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell dir floor msg fence first more(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result)as(G&C&Words).
split;[exact(YgR last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
split.
{ intros Links;apply(Ycc last t Final).
exact(Yib6 post last packet(ValWord packet)bs tx msg fence first more(w2n stop-w2n packet) (or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Result(Ycc mid post Post Links)). }
intros a End;change(memory(Yj t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End QcbI.
