From Candidate Require Import ProofBatch0088 ProofBatch0040 ProofBatch0063 ProofBatch0078 ProofBatch0051 ProofBatch0002 ProofBatch0054 ProofBatch0057 ProofBatch0047 ProofBatch0072 ProofBatch0080 ProofBatch0104 ProofBatch0093 ProofBatch0044 ProofBatch0006 ProofBatch0000 ProofBatch0089 ProofBatch0073 ProofBatch0071 ProofBatch0114 ProofBatch0112 ProofBatch0079 ProofBatch0074 ProofBatch0111 ProofBatch0011 ProofBatch0062 ProofBatch0068 ProofBatch0007 ProofBatch0105 ProofBatch0077 ProofBatch0070 ProofBatch0067 ProofBatch0056 ProofBatch0036 ProofBatch0023 ProofBatch0018 ProofBatch0021 ProofBatch0014 ProofBatch0003 ProofBatch0039 ProofBatch0028 ProofBatch0024 ProofBatch0012 ProofBatch0013 ProofBatch0069 ProofBatch0085 ProofBatch0095 ProofBatch0090 ProofBatch0103 ProofBatch0076 ProofBatch0065 ProofBatch0029 ProofBatch0075 ProofBatch0052 ProofBatch0053 ProofBatch0061 ProofBatch0046 ProofBatch0037 ProofBatch0055 ProofBatch0034 ProofBatch0001 ProofBatch0035 ProofBatch0010 ProofBatch0038 ProofBatch0032 ProofBatch0026 ProofBatch0113 ProofBatch0020 ProofBatch0060 ProofBatch0059 ProofBatch0009 ProofBatch0049 ProofBatch0019 ProofBatch0058 ProofBatch0092 ProofBatch0091 ProofBatch0025 ProofBatch0087 ProofBatch0083 ProofBatch0097 ProofBatch0045 ProofBatch0098 ProofBatch0094 ProofBatch0096 ProofBatch0100 ProofBatch0102 ProofBatch0086 ProofBatch0084 ProofBatch0066 ProofBatch0082 ProofBatch0064 ProofBatch0004 ProofBatch0101 ProofBatch0022 ProofBatch0081 ProofBatch0043 ProofBatch0005 ProofBatch0107 ProofBatch0099 ProofBatch0109 ProofBatch0108 ProofBatch0110.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
Module QAx.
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
Import QXo Qbd Qd6 Qvv Qa9 Qac QHb QaI QaR Qaq Qas Qkm QyD QboF QsT QaW.
Open Scope N_scope.
 
Definition YqK {F}(origin s:state 64 F)bs tx sources:=exists h os fs,List.Forall2(YaR s bs)block_rows os/\
List.Forall2(YaR s tx)tx_rows fs/\
(forall r,List.In r(os++fs) ->Ybd s h r) /\
(forall r,List.In r(os++fs) ->Yaw(Ydp sources)r) /\Yb9(YQg bs tx(os++fs))origin s.
Lemma Yhd7 {F}(origin s:state 64 F)bs tx sources h os fs:YqK origin s bs tx sources ->List.Forall2(YaR s bs)block_rows os ->List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybd s h r) ->
(forall r,List.In r(os++fs) ->Yaw(Ydp sources)r) /\
Yb9(YQg bs tx(os++fs))origin s.
Proof.
intros(h0&os0&fs0&B&T&R&Apart&Earlier)Bl Tr Ready.
assert(Eo:os0=os)by(exact(YsJ s h0 h bs _ _ _ B Bl(fun r I=>R r(in_or_app _ _ _(or_introl I)))(fun r I=>Ready r(in_or_app _ _ _(or_introl I))))).
assert(Ef:fs0=fs)by(exact(YsJ s h0 h tx _ _ _ T Tr(fun r I=>R r(in_or_app _ _ _(or_intror I)))(fun r I=>Ready r(in_or_app _ _ _(or_intror I))))).
subst os0 fs0;exact(conj Apart Earlier).
Qed.
Lemma Yhd8 {F}(origin s t:state 64 F)bs tx sources h os fs:YqK origin s bs tx sources ->List.Forall2(YaR s bs)block_rows os ->List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybd s h r) ->w2n bs+72<dimword 64 ->w2n tx+72<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->Yb9(YQg bs tx(os++fs))s t ->YqK origin t bs tx sources.
Proof.
intros St B T R LB LT D Byte Keep.
exists h,os,fs;split;[|split;[|split]].
- exact(Y33 s t bs _ _ 72 D LB Yh2D(fun a C=>Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)B).
- exact(Y33 s t tx _ _ 72 D LT YCz(fun a C=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)T).
- exact(Yh2E s t h h bs tx _ D Byte(N.le_refl _)Keep R).
- destruct(Yhd7 origin s bs tx sources h os fs St B T R)as(Away&Earlier).
split;[exact Away|].
intros b len a J C;exact(eq_trans(Keep b len a J C)(Earlier b len a J C)).
Qed.
Lemma Yhd9 {F}(origin s t:state 64 F)bs tx msg fence first owns X sources:Y7 s bs tx msg fence first owns ->Yjy s bs tx msg owns X ->memaddrs t=memaddrs s ->be t=be s ->Yb9 X s t ->YqK origin s bs tx sources ->YqK origin t bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&B&T&MF&Fst&Limit&_&_&Bl&Tr&W&Group&_)Cover D Byte Keep St.
specialize(Cover h old fs ws H Bl Tr W Group).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
refine(Yhd8 origin s t bs tx sources h os fs St Bo Tr(fun r I=>proj1(proj1 Group r(Incl r I)))_ _ D Byte _);try(pose proof(w2n_lt h);lia).
intros b n a Owned C.
assert(Cell:Yh8 bs tx msg(((os++tail)++fs)++ws)a).
{ destruct Owned as[(-> & ->)|[(-> & ->)|(r&I&S)]].
- left;unfold YB in*;lia.
- right;left;exact C.
- right;right;right;exists r,b,n;exact(conj(Incl r I)(conj S C)). }
destruct(Cover a Cell)as(p&k&A&L);exact(Keep p k a A L).
Qed.
Lemma YhdA {F}(origin s t:state 64 F)bs tx sources:Yl t=Yl s ->YqK origin s bs tx sources ->YqK origin t bs tx sources.
Proof.
intros Frame(h&os&fs&B&T&R&Apart&Em). exists h,os,fs;split;[|split;[|split]].
- change(List.Forall2(YaR(Yl t)bs)block_rows os);now rewrite Frame.
- change(List.Forall2(YaR(Yl t)tx)tx_rows fs);now rewrite Frame.
- intros r I;exact(YBu s t h r Frame(R r I)).
- split;[exact Apart|].
intros b len a J C;exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Em b len a J C)).
Qed.
Lemma YhdB {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)sources:Y7 s bs tx msg fence first(fun b n=>owns b n \/Ydp sources b n) ->YqK s s bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&_&_&_&_&_&_&_&Bl&Tr&_&Group&_).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
exists h,os,fs;split;[exact Bo|split;[exact Tr|split]].
- intros r I;exact(proj1(proj1 Group r(Incl r I))).
- split;[|intros b len a J C;reflexivity];intros r I b n c k S;exact(proj2(proj1 Group r(Incl r I))b n c k(or_intror S)).
Qed.
End QAx.
Module Qc8w.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QaA Qfo Qbd Qar QA8 QY QT QNT QbF QGl Qt6 QboE Qc8i QMV Qvv Qa9 Qb9 QAx QBn QeJ QjH QaI QaR QN QSh Qas Qaz Qvx QyD QsT Qb8w QsS Qae Qea Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhdC {F}(start s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X(extra reserve:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->Ydn s bs tx buf arr msg owns X ->YqK start s bs tx sources ->YlX s bs bo buf(Ydp sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb1 s tx ->YhN s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->Y7 s bs tx msg fence first extra ->
(forall r,List.In r sources ->Yau r=32 ->Yaw extra r) ->
(forall b k,reserve b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n tx) ->
(forall h old,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->Yaw reserve r) ->exists hp old others,YhE s hp(fun b k=>merge_protected bs tx extra b k \/reserve b k)bs tx arr old others/\
(forall v,Yf8 sources v ->Y1y others v).
Proof.
intros owns bytes Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Limits Prior.
destruct(YVg s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&_).
pose proof(Y0j s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(YM6 s bs tx msg fence first owns(fun _ _=>False)extra(Yej s bs tx msg fence first(fun b k=>owns b k \/False)owns(proj1 Reg)ltac:(intros b k[J|J];[exact J|contradiction]))Extra)as Combined.
destruct Reg as(_&top&parts&records&zones&os&fs&ix&Pt&_&Os&_&Gr&Strong&_).
pose proof Combined as(hp&old&fresh&warm&H&A&Max&BL&_&_&_&_&Bs&Ts&Old&Fresh&_&Group&ND&Bounds).
assert(Eh:hpt=hp)by(unfold Yo in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yo in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(YsJ s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->YaB s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=fun b k=>merge_protected bs tx extra b k \/reserve b k).
assert(Inc:forall b k,merge_protected bs tx extra b k ->owns b k \/False \/extra b k).
{ intros b k[[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yaw(Ydp sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Ya8 s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaQ s hp row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj s bs 72=panSem.Word(Yx r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybd s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(Yhd7 start s bs tx sources hp o1 fresh St B1 Fresh R1)as(Gap&_).
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:Yc1 s hp(fun b k=>Rgn b k \/Ydp sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G&Apart).
split;[exact G|intros b k c l[[O|P]|S]Seg].
+exact(Apart b k c l(Inc b k O)Seg).
+apply in_app_or in I as[J|J];[exact(Prior hp old Old Rd r J b k c l P Seg)|].
destruct(YhTM _ _ _ r Fresh J)as(spec&Ispec& ((_&Slot) &_)).
pose proof(Fields spec(Yx r)Ispec Slot).
pose proof(Yt4 s hp r c l G Seg).
destruct(Limits b k P)as(_&_&Cut);left;lia.
+exact(Avoid r I b k c l S Seg).
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yx(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YMR _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yau r=32 ->Ybd s hp r/\w2n tx+72<=w2n(Yx r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B&Key&Str&Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min&Ak&An&Ao&_&Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->Yau r=32 ->Yaw Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready&Lo).
pose proof(Yt4 s hp r c l Ready Seg).
destruct J as[J|P];[|destruct(Limits b k P)as(_&_&Cut);left;lia].
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
assert(Wide:forall b k,Rgn b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[O|P];[exact(Bounds b k(Inc b k O))|].
destruct(Limits b k P)as(Lb&Lk&Cut).
destruct(Bounds tx 72(or_introl OT))as(_&_&Hi);lia. }
destruct(YhWC s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U
Wide K L T(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Rows Fields Src Pair Away)as(others&Top&Cover).
exists hp,old,others;exact(conj Top Cover).
Qed.
End Qc8w.
Module Qc8x.
Import Qc8R QY Qae Qc8h Qc56 QeJ Q8p.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import QaA Qar QA8 QY QT QcQ QbF QQ Qc55 Qc8i Qvv QJ QUt Qc8w QAx QBn QjH QaR QN Qas QG Qc4p Qaz Qvx Qu4 QsT QsS Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhdD {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->Ydn s bs tx buf arr msg owns X ->YVU s bs tx sources ->YlX s bs bo buf(Ydp sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb1 s tx ->Yia s tx hp0 outer sources ->YhN s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd7 s bw) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Y7 s bs tx msg fence first extra ->
(forall r,List.In r sources ->Yau r=32 ->Yaw extra r) ->exists h rows peers oldOwn,YhE z h oldOwn bs tx arr rows peers/\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\
(forall b k,extra b k ->oldOwn b k) /\
(exists bound,Yhbf z bs dir bound/\w2n bound<=w2n h/\
forall start,Yo s start ->w2n start<=w2n bound) /\
Yhbo z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtO z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
assert(Stable:YqK s s bs tx sources).
{ destruct St as(h&os&fs&B&F0&Ready&Away&_).
exists h,os,fs;refine(conj B(conj F0(conj Ready(conj Away _)))).
intros b len a Part Cell;reflexivity. }
destruct(YhdC s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X
extra(fun _ _=>False)Reg Work Stable Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep
ltac:(intros b k Bad;contradiction)ltac:(intros h os Bl Rd r In b k c len Bad;contradiction))as(hp&old&others&Top&Cover).
destruct(YhWH s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw&Seed).
destruct(YhcE initial s z ret hp _ bs tx arr old others _ bw _ M At Top Seed Run)as(h&rows' &peers&Final&All).
pose proof(Y0j s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
destruct(YhWI s z ret Run)as(y&Route&Tail).
destruct(Yhc0 initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret
hp _ old others _ bw _ M At Route Tail Room Begin Top Seed(Empty bw(proj1 Seed)))as(_& (bound&Le&Frontier&Ceiling) &Late&_).
assert(Age:forall start,Yo s start ->w2n start<=w2n bound).
{ intros start H;pose proof(proj1 Top)as P.
unfold Yo in P,H;rewrite P in H;injection H as<-;exact Le. }
exists h,rows',peers,(fun b k=>merge_protected bs tx extra b k \/False).
split;[exact Final|split;[left;right;left;split;reflexivity|split;[|exact(conj(ex_intro _ bound(conj Frontier(conj(Ceiling h(proj1 Final))Age)))(conj Late All))]]].
intros b k J;left;right;right;exact J.
Qed.
End Qc8x.
Module Qc8y.
Import Qc8R Qae Q8p.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import QaA Qar QA8 QY QT QcQ QbF QQ Qc55 Qc8i Qvv QJ QUt Qc8w QAx QBn QjH QaR QN Qas QG Qc4p Qaz Qvx Qu4 QsT QsS Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qc8x Qfo QIk Qaq.
Lemma YhdE {F}(s:state 64 F)bs tx msg fence first packet bytes X:Y7 s bs tx msg fence first X ->X packet bytes ->96<=bytes ->Y7 s bs tx msg fence first(fun p k=>(p=packet/\k=96) \/False).
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds)Part Size.
exists h,os,fs,ws;do 13(split;[assumption|]).
specialize(Bounds packet bytes Part).
split;[split;[|exact Pairs]|split;[exact ND|intros b k[(-> & ->)|[]];lia]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|].
intros b k c l[(-> & ->)|[]]P.
specialize(Ap packet bytes c l Part P);unfold YV in*;lia.
Qed.
Theorem YhdF {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->Ydn s bs tx buf arr msg owns X ->YVU s bs tx sources ->YlX s bs bo buf(Ydp sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb1 s tx ->Yia s tx hp0 outer sources ->YhN s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd7 s bw) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Y7 s bs tx msg fence first extra ->
(forall r,List.In r sources ->Yau r=32 ->Yaw extra r) ->96<=bytes ->(forall r,List.In r sources ->Yau r=32 ->w2n packet+96<=w2n(Yx r)) ->exists h rows peers oldOwn,YhE z h oldOwn bs tx arr rows peers/\
oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96/\
(forall b k,extra b k ->oldOwn b k) /\
(exists bound,Yhbf z bs dir bound/\w2n bound<=w2n h/\
forall start,Yo s start ->w2n start<=w2n bound) /\
Yhbo z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtO z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep Size Late.
pose proof(YhdE s bs tx msg fence first packet bytes owns(proj1 Reg)
(or_intror(conj eq_refl eq_refl))Size)as Packet.
pose proof(YM6 s bs tx msg fence first(fun p k=>p=packet/\k=96) (fun _ _=>False)extra Packet Extra)as Together.
destruct(YhdD initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X _
Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Together)as(h&rows' &peers&oldOwn&Top&Prefix&All&Ready).
{ intros r I Width b len c k[(-> & ->)|[[]|Part]]Piece.
- left;pose proof(Late r I Width).
pose proof(Ypx s hp0 r c k(proj1(R r I Width))Piece);lia.
- exact(Sep r I Width b len c k Part Piece). }
exists h,rows',peers,oldOwn;split;[exact Top|split;[exact Prefix|split;[|split;[|exact Ready]]]].
- apply All;left;auto.
- intros b k J;apply All;right;now right.
Qed.
End Qc8y.
Module Qmm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qauu QtD QbP QacE QacG QacW Qac6 Qga QbY Qap QZ QWJ QZ8 Qag ProtectedGlobal Qa2 QY Qc0 QaA Qar Qbf Qae Qad Qac Qai QaB QaP Qab QN QT QJ Qaf QQ QG Qaa QU.
Import QavO Qls QfO Qm0 QdW Qaq Qas.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QwC QdW Qas.
Definition YcS(area:word 64->N->Prop) (tx b:word 64)len:=w2n b+len<=w2n tx/\area b len.
Lemma YhdG {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n tx).
Proof.
intros(h&ps&rs&zs&D&Snap&Ix&L&B&Regions&Pieces&Index&_).
exists h,ps,rs,zs;do 6(split;[assumption|]);split.
- intros b len P;exact(proj1(Pieces b len P)).
- intros item I R b len P;exact(proj1(Index item I R b len P)).
Qed.
Section RegionStores.
Variable area:word 64->N->Prop.
Local Lemma YhdH {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->Yo s hp ->Yo t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->Yn6 t bs pl rows n bo arr tx log buf cell directory floor(YcS area tx).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h&old&fresh&warm&H&_&_&_&TxFit&Low&High&First&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct C as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
pose proof(proj1 Dir)as H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Weak:Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exists hp,parts,records,zones;split;[exact Dir|split;[exact Snap|split;[exact Ix|split;[exact Floor|split;[exact Bound|split;[exact Regions|]]]]]].
split;[intros b len P;pose proof(proj1(proj1 Reads b len P));lia|].
intros item I R b len S;pose proof(proj1(proj1(proj2 Reads)item I R b len S));lia. }
pose proof(YeFp s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Weak Ptr Top D B Names Index Keep)as After.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell directory floor _(YRJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After)).
destruct Snap as(os&fs&Bl&Tr&Group&_).
destruct(Ix hp os fs Ptr Bl Tr Group)as(item&Name&_&_&Ready&_).
assert(Seed:YqI s directory(w2n tx)parts records zones item).
{ exists hp;split;[exact Dir|split;[|auto]];split.
- intros b len P;exact(proj1(proj1 Reads b len P)).
- intros i I R b len P;exact(proj1(proj1(proj2 Reads)i I R b len P)). }
assert(Frame:forall b len,Yen s hp directory parts records zones b len \/YZ item b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len[P|P]a(L&R).
- pose proof(proj1(proj1 Reads b len P));apply Keep;[lia|left;lia].
- pose proof(proj1(proj1(proj2 Reads)item Name Ready b len P));apply Keep;[lia|left;lia]. }
destruct(YMH s t directory _ _ _ _ _ hp hp Seed M Ptr Top(N.le_refl _)D B Names Index Frame)as(final&Last&_&_&New).
exists final,parts,records,zones;split;[exact Last|].
exact(Yhb3 s t hp final directory parts parts records zones _ item Dir Reads(fun b len P=>Frame b len(or_introl P))Name Index Ready New).
Qed.
Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yag false].
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:YdT child.
Hypothesis Fr:YH child.
Hypothesis Link:Yj en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->reached YaI en p s ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->Yn6 t bs pl rows n bo arr tx log buf cell directory floor(YcS area tx).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbI k _(Ybx k depth)p(Check k In)s t _(YP _ _(proj1 M)_ _ At)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YhdH s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem YhdI(s t:state 64 F):reached YaI en Yoa s ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->evaluate(Yoa,s)=(None,t) ->YaT t bs tx msg fence first owns/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor(YcS area tx).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd8s en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem YhdJ(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaI en ->reached YaI en YfD s ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->evaluate(YfD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaT t bs tx msg fence first owns/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor(YcS area tx).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(Yd8v start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YSe start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End RegionStores.
End Qmm.
Module QnM.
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
Import Qdh QcI QbP QdW Qj7 Qb9 Qac QkB QN Qaq Qas Qae Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qpp QOT QOl Qd8 QbA QcF.
Import Qnp Qls Qmm Qm0 QwC QfO.
Import QLD QrD Qoh QEE Qzn.
Definition YhZ(s:S)(b:word 64)len:=forall w item,YaC s w item ->forall c k,YZ item c k ->YV b len c k.
Lemma YhdK(s:S)dir:YKb s dir ->Yhci s dir ->Yih s(YcS(YhZ s)).
Proof.
intros(h&ps&rs&zs&ix&D&Name&Ready&Gap) (h0&more&others&extras&Alt&Away)hp tab H A.
pose proof(proj1 D)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
rewrite(proj1(proj2 D))in A;injection A as<-.
destruct(YeFY s hp dir ps rs zs(w2n hp)D(N.le_refl _))as(B&I).
pose proof(proj1 Alt)as Ptr0;unfold Yo in Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
exists hp,more,(Yte s hp dir),extras.
refine(conj(YK3 s hp dir more others extras Alt)(conj _(conj _ _))).
- intros b len J;pose proof(YG6 s hp dir more ps rs extras zs b len D J)as P;split;[exact(B b len P)|].
intros w item Live;exact(Gap w item Live b len(or_introl P)).
- intros q N R b len P;split;[exact(I q N R b len P)|].
assert(q=ix).
{ refine(Ya8 s hp hp q ix(YaQ _ _ _ R)
(YaQ _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst q;intros w item Live;exact(Gap w item Live b len(or_intror P)).
- intros ad R k;pose proof(R _ _ _ Alt)as A0.
destruct Alt as(_&_&_&_&_& [Lists _ _ _ _ Limit]).
refine(YD6 s(extras ad k)_ ad _ _ _(Lists ad A0 k)).
intros b len Z;split;[exact(Limit ad k b len A0 Z)|].
intros w item Live c n Q;exact(Away w item Live c n Q ad k b len A0 Z).
Qed.
 
Lemma YhdL(s t:S)dir tx parts records zones ix w item:YdK t dir(YcS(YhZ s)tx) ->YqI t dir(w2n tx)parts records zones ix ->YaC s w item ->YbX t tx w item ->YKb t dir.
Proof.
intros(h&ps&rs&zs&D&B&I&_)(hp&Dir&_&Name&Ready)Prior(World& (_&Slot) &_&_&R).
pose proof(proj1 D)as H;pose proof(proj1 Dir)as A;unfold Yo in H,A;rewrite H in A;injection A as<-.
exists h,ps,rs,zs,ix;refine(conj D(conj Name(conj Ready _))).
intros v q(top&_&_&_&_&W& (_&SlotQ) &_&_&Rq)b len Read.
rewrite World in W;injection W as<-.
assert(q=item).
{ refine(Ya8 t top tx q item(YaQ _ _ _ Rq)
(YaQ _ _ _ R)_);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct Read as[P|P].
- exact(proj2(B b len P)w item Prior).
- exact(proj2(I ix Name Ready b len P)w item Prior).
Qed.
Lemma YhdM {F}(s:state 64 F)hp dir ps rs zs area:YcM s hp dir ps rs zs ->Yhb0 s rs area ->YcM s hp dir ps rs(YGT zs(fun _ _=>area)).
Proof.
intros(H&Name&Minimum&Bounds&Index& [L R C A P B])Lists.
refine(conj H(conj Name(conj Minimum(conj Bounds(conj Index _)))));constructor.
- intros ad Known k;exact(YezO s zs(fun _ _=>area)ad k(L ad Known k)(Lists ad Known k)).
- exact R.
- intros ad k b len Known[(v&n&Z&Low&High)_].
destruct(C ad k v n Known Z)as(x&size&Own&Start&End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len Known Other[(v&n&Z&Low&High)_].
destruct(A ad peer k v n Known Other Z);unfold YV;lia.
- intros ad peer k j Known Other Ne b len q size[(v&n&Z&Low&High)_] [(w&m&Q&Start&End)_].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold YV;lia.
- intros ad k b len Known[(v&n&Z&Low&High)_];specialize(B ad k v n Known Z);lia.
Qed.
Lemma YhdN(s t:S)dir tx w item:YdK t dir(YcS(YhZ s)tx) ->YaC s w item ->YbX t tx w item ->Yhci t dir.
Proof.
intros(h&ps&rs&zs&D&_&_&Lists)Prior(World& (_&Slot) &_&_&R).
exists h,ps,rs,(YGT zs(fun _ _=>YcS(YhZ s)tx)).
split;[exact(YhdM t h dir ps rs zs _ D Lists)|].
intros v q(top&_&_&_&_&W& (_&SlotQ) &_&_&Rq)c k Seg ad j b n Known[_(p&len& (_&Gap) &Lo&Hi)].
rewrite World in W;injection W as<-.
assert(q=item).
{ refine(Ya8 t top tx q item(YaQ _ _ _ Rq)
(YaQ _ _ _ R)_);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct(Gap w item Prior c k Seg);unfold YV;lia.
Qed.
End QnM.
Module Qc8z.
Import QnM.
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
Import Qdh QcI QbP QdW Qj7 Qb9 Qac QkB QN Qaq Qas Qae Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qpp QOT QOl Qd8 QbA QcF.
Import Qnp Qls Qmm Qm0 QwC QfO.
Import QLD QrD Qoh QEE Qzn.
Import Q97 QfM.
 
Lemma YhdO(s t:S)dir ws item:Y44 s t dir ->YaC s ws item ->YaC t ws item ->Yhci s dir ->Yhci t dir.
Proof.
intros Pass Old New(hp&ps&rs&zs&D&Gap).
set(area:=fun b len=>forall c k,YZ item c k ->YV b len c k).
assert(Seed:Yhb5 s dir area).
{ exists hp,ps,rs,zs;split;[exact D|].
destruct D as(_&_&_&_&_& [Lists _ _ _ _ _]).
intros ad A k;refine(YD6 s(zs ad k)area ad _ _ _(Lists ad A k)).
intros b len Z c n I;exact(Gap ws item Old c n I ad k b len A Z). }
destruct(Pass area Seed)as(h&a&r&z&Dir&L).
exists h,a,r,(YGT z(fun _ _=>area));split.
- exact(YhdM t h dir a r z _ Dir L).
- intros w q Q c k J ad i b n A[_(u&m&Safe&Lo&Hi)].
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
destruct(Safe c k J);unfold YV;lia.
Qed.
End Qc8z.
Module Qc90.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
Definition YhdP(start t:state 64 HostMemory.HostMemory) (bs arr packet:word 64):=
(exists hp world item,Yo t hp/\Yba start world/\
YbX t hp world item/\Ycf t world bs/\
forall b len,YZ item b len ->w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b/\
Yuq t bs(fun old=>forall r,List.In r old ->forall c k,YZ r c k ->YV b len c k))) /\
forall h world q,Yo t h ->YbX t h world q ->forall b len,YZ q b len ->~YB b len(packet+n2w 40)%w.
 
Lemma YhdQ(start s t w:state 64 HostMemory.HostMemory)bs pl msg tx arr hp old others(owns:word 64->N->Prop)ws item(packet:word 64):88<=w2n pl ->w2n arr+128<=w2n msg+176 ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->Yba start ws ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Yg9 s ws bs pl msg(YdF msg item)item ->
(forall b len,YdF msg item b len ->YV b len packet 96) ->owns(n2w 88:word 64)(w2n bs+80-88) ->
(forall b len,YdF msg item b len ->owns b len) ->memaddrs t=memaddrs s ->be t=be s ->Yb9 owns s t ->Yl w=Yl t ->YhE w hp owns bs tx arr old others ->YhdP start t bs arr packet.
Proof.
intros Low Floor Before End Work W Data Gap Early High Dom Byte Keep Frame Top.
destruct Top as(Hw&A&Cap&Bs&Ts&Bl&Tr&Rd&Gr&ND&Ap&Bounds&_&_&_&OB&OT).
assert(H:Yo t hp).
{ change(Yo(Yl t)hp);rewrite<-Frame;exact Hw. }
assert(New:Yg9 t ws bs pl msg(YdF msg item)item).
{ refine(Yh3L s t ws bs pl msg _ item Low Dom Byte _ _ Data).
- intros p k a J;exact(Keep p k a(High p k J)).
- intros a L U;apply(Keep _ _ a Early);unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(YXb t ws bs pl msg _ item hp New W
ltac:(pose proof(Bounds bs 80 OB);lia)
(fun p k J=>proj2(proj2(Bounds p k(High p k J)))))as Cache.
destruct New as(_&Placed&_&_&_&_&Loc&_).
split.
- exists hp,ws,item;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Loc b len Seg)as[(_&L)|Late];[now left|right;split;[lia|]].
apply(YpT w t bs _(eq_sym Frame)).
intros top xs Bind Ready r I c k Sg.
assert(E:xs=old).
{ refine(Yhx w top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(YaQ w top q(Ready q Iq)).
- intros q Iq;exact(YaQ w hp q(Rd q Iq)). }
subst xs;exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len c k(High b len(conj Seg Late))Sg).
- intros h world q P(Name& (_&Slot0) &_&_&R0)b len Seg Cell.
destruct Cache as(_& (_&Slot) &_&_&R).
rewrite W in Name;injection Name as<-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(Ya8 t hp h item q(YaQ _ _ _ R)(YaQ _ _ _ R0)Addr).
subst q;unfold YB in Cell;rewrite Yq in Cell by lia.
destruct(Loc b len Seg)as[(_&L)|Late];[lia|].
specialize(Gap b len(conj Seg Late));unfold YV in Gap;lia.
Qed.
End Qc90.
Module Qc91.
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
Import Qdh QcI QbP QdW Qj7 Qb9 Qac QkB QN Qaq Qas Qae Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qpp QOT QOl Qd8 QbA QcF.
Import QrD Qnp QC7 Qep Qxf.
 
Lemma YhdR(s:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes ws item c k:Yyy s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YKb s dir ->YaC s ws item ->YZ item c k ->Yyy s bs pl rows n bo arr tx log buf cell dir floor c k.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&_)
(top&ps&rs&zs&ix&D&N&R&Gap)Live Seg.
assert(top=hp)by(pose proof(proj1 D)as A;unfold Yo in A,H;rewrite H in A;now injection A);subst top.
assert(ix=index).
{ refine(Ya8 s hp hp ix index(YaQ _ _ _ R)
(YaQ _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst ix.
assert(Sub:forall v,Yte s hp dir v ->records v)by(intros v V;exact(V _ _ _ Dir)).
assert(Shrink:forall p len,Ycx parts records zones p len ->Ycx parts(Yte s hp dir)zones p len).
{ intros p len(C&A&Z);split;[exact C|split].
- intros v V;exact(A v(Sub v V)).
- intros v j q l V;exact(Z v j q l(Sub v V)). }
exists hp,parts,(Yte s hp dir),zones,old,fresh,index.
split;[exact H|split;[exact(YK3 _ _ _ _ _ _ Dir)|]].
split;[exact B|split;[exact T|split;[exact Group|split;[exact Strong|split]]]].
- intros r I b len P;exact(Shrink b len(Sep r I b len P)).
- split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split]]]]]].
+intros b len P;exact(Shrink b len(Safe b len P)).
+split.
*destruct Floor as(L&A&Z);split;[exact L|split].
-- intros ad V;exact(A ad(Sub ad V)).
-- intros ad j b len V;exact(Z ad j b len(Sub ad V)).
*split;[exact Bound|split].
-- destruct Regions as(C&A&E&G&I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ A)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;intros b len P;refine(Gap ws item Live b len _ c k Seg).
++left;exact(YG6 _ _ _ _ _ _ _ _ _ _ D P).
++now right.
Qed.
Lemma YhdS(s:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes ws msg X item:Yyy s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yg9 s ws bs pl msg X item ->
(forall c k,YdF msg item c k ->Yyy s bs pl rows n bo arr tx log buf cell dir floor c k) ->YKb s dir.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&_&_&_&_&_&Name&_&Start&Ready&_&_&_&Floor&_)Low Above W Data Frames.
exists hp,parts,(Yte s hp dir),zones,index.
refine(conj(YK3 _ _ _ _ _ _ Dir)(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(Yhc3 s ws bs pl msg X item W Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High].
- right;destruct Read as[P|I].
+pose proof Dir as(_&_&_&_&_&Lists).
pose proof(Yu2 s hp dir parts records zones floor Lists Floor b len(YG6 _ _ _ _ _ _ _ _ _ _ Dir P));lia.
+pose proof(Yde s hp index b len Ready I);lia.
- destruct(Frames c k(conj Seg High))as(top&ps&rs&zs&_&_&ix&Ptr&D&_&_&_&_&_&N&_&_&R&_&_&_&_&_&_&Gap&GapI).
assert(top=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Read as[P|I].
+exact(Gap b len(YG6 _ _ _ _ _ _ _ _ _ _ D P)).
+assert(ix=index).
{ refine(Ya8 s hp hp ix index(YaQ _ _ _ R)
(YaQ _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(GapI b len I).
Qed.
End Qc91.
Module Qc92.
Import Q1x Q2G Q2t Qc8y Qvm Q97 Qqw QLD Qc8z QfM QMm.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import finite_map.
Import string.
Import mlstring.
Import QIL QaV Qbg Qav Qaj QSM Qlo Qa3 Qiv QyY QbN QoY Qck Qah QcD QNy QsS Qcj Qb9 Qb3 Qaq Qa9 Qbd Qaz QaH Qad QZ QaQ Qas Qb61 QgF QU QJ Qay Qew Qfw QdR.
Import alignment.
Import Qb64 QawB QWL QaI Qbe QNy QsS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8 QkH QmM QmN QY QaH.
Import Qbm Qiw Qa0 Qol Qaq Qb3 QuP QvQ QXB QXj QaN5 Ql1 Qjm QfS QjY Qak Qde QV0 Qb65 QoX Qbq QBf QKR QaW Qag Qa7 Qc9 Qb64 QbA Qa3 Qas Qbd QaQ QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Import Qvv Qea QNT QSh QgF Qaz.
Import Qc52 Qb8w Qt6 QsT Qc53 QsS.
Import QMV Qb90 Qc54 Qu4 Qb8E QcQ.
Import Qc55 Qc56 QaR QGl QyD Ql7 Qae.
Import Qc4p QA8 Qvx QBn QboE Qb9 Qa3 Qc5A Qc3w Qyz QwU Qac QZ QIM.
 
Import Qkm Qc8h Qaw9 QaA QbF Qar QfJ QjH Qc8i QgT Qc90 Qc8u Qbp7 Qxf Qboj QK9 Qag Qne Qb8 QeJ Qan Qc91 Qnp QcI Qpp QC7 Q29 Qc8j Q4n QHn QTT.
Theorem YhdT(initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)en ->Yl en=Yl next ->evaluate(Yi guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yl t=Yl z ->
(exists Z,YkB next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\
Yh45 next bs pl tx msg fence first(Yhd3 Z sources) /\
YhN next hp0 sources Z/\Yia next tx hp0 outer sources/\
Ydn next bs tx buf arr msg owns Z/\YVU next bs tx sources/\
YlX next bs bo buf(Ydp sources)) ->Yoh b bs bo arr tx buf lo next ->
(forall a,YB tx 72 a ->memory next a=memory b a) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yb1 b tx ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->
(forall r,List.In r sources ->Yau r=32 ->w2n packet+96<=w2n(Yx r)) ->96<=w2n stop-w2n packet ->
(forall bw,Yj next bs 32=panSem.Word bw ->Yd7 next bw) ->w2n packet+96<=dimword 64 ->w2n buf+64<=w2n tx ->YlM next dir/\YmA next msg/\Yhc5 next bs ->
((forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Yba initial ws) ->YhdP initial t bs arr packet/\exists directory,YlM t directory/\YFj t bs/\(Yhca t bs arr packet/\YhcU t bs arr packet buf) /\(forall world q,YaC t world q ->YiK bs buf q)) /\
YeZ t bs arr/\Yb9(YCl bs arr)next t/\
(YcG en bs ->YcG z bs) /\
YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z/\
forall a,(88<=w2n a/\w2n a+8<=w2n bs) \/YgR pl bo a ->memory z a=memory en a.
Proof.
intros owns Room M At E Run Exit(X&Loop& (Lpl&ws0&item&W0&Data&Runtime) &R&D&W&St&Peer) (Protected&Rows&_)Tx Order Front Low Before Fit K L T Fields Floor Pair Late SizePacket Empty Limit BufEnd((Layout&Zones) &Headers&Storage).
pose proof(Y3m next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp&os&fs&ws&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb1 en tx).
{ apply(YhK b en tx Fields).
intros spec I;pose proof(YCz spec I).
transitivity(Yj next tx(record_offset spec));[exact(f_equal(fun x=>Yj x tx(record_offset spec))E)|].
unfold Yj;apply Tx;unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yj en bs 32=panSem.Word bw ->Yd7 en bw).
{ change(forall bw,Yj(Yl en)bs 32=panSem.Word bw ->Yd7(Yl en)bw);now rewrite E. }
pose proof(Yhd1 next bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X Loop)as Pkt.
pose proof Data as(_&_&_&_&_&_&_&High).
assert(Away:forall r,List.In r sources ->Yau r=32 ->Yaw(YdF msg item)r).
{ intros r I Wd p k c l J Seg.
destruct(proj2(High p k J)c l(ex_intro _ r(conj I(conj Wd Seg))))as[AwayL|AwayR];[now right|now left]. }
destruct(Yhc2 initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YdF msg item)Room M At(proj1 En) (Yzv next en bs tx buf arr msg owns X E W)
(YhVq next en bs tx sources E St)(YWd next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YpT next en bs _ E Rows)FieldsE(YMf next en tx hp0 outer sources D(YDG next next en tx E(YUv next tx))Ts)
(YS3 next en hp0 sources X E R)Floor Pair EmptyEn Run(YuU next en bs tx msg fence first _ E Runtime)Away)as(Intervals& (region&Inc&Keep&End) &Final&Words&IndexResult&CatalogResult&Carry&IxTrace&Early).
assert(Extended:forall a,(88<=w2n a/\w2n a+8<=w2n bs) \/YgR pl bo a ->memory z a=memory en a).
{ intros a[Lo|Old];[|exact(Early a Old)].
refine(Keep(n2w 88)(w2n bs+80-88)a(Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))_).
unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(conj IndexResult(conj CatalogResult Extended))as Route.
split.
{ intros Work.
destruct End as(w&h&old&others&Fw&Top).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Wt:FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws0)).
{ rewrite(f_equal(@globals 64 HostMemory.HostMemory)Exit:globals t=globals z).
rewrite(Yar _ _(proj1 decoder_keeps_ws)(Yi guestFn_merge_tx_into_block,en)
(YP _ _(proj1 M)_ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
cbn[snd];rewrite(f_equal(@globals 64 HostMemory.HostMemory)E:globals en=globals next);exact W0. }
pose proof(proj1(proj1 En))as(h0&os0&fs0&ws1&_&_&_&BT0&TF0&FM0&_).
split.
2:{ exists dir;pose proof(Y0j en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yeg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 En)))as Begin.
pose proof(YwI next ws0 bs pl msg _ _ item Data(fun p k J _=>J))as Small.
pose proof Runtime as(hCache&os1&fs1&warm&Ptr&A&Cap&Bl&Tl&Fm&Mf&Fh&_&_&_&_&_&_&_&Bounds).
assert(Live:YaC next ws0 item).
{ exists hCache;split;[exact Ptr|split;[exact A|split;[exact Cap|split]]].
- pose proof(proj1(Work _ Wt))as Bound;change(w2n YG)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(YXb next ws0 bs pl msg _ item hCache Small W0 ltac:(lia)
(fun p k J=>proj2(proj2(Bounds p k J)))). }
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws0)).
{ rewrite<-(f_equal(@globals 64 HostMemory.HostMemory)Exit:globals t=globals z);exact Wt. }
assert(DataZ:Yg9 z ws0 bs pl msg(YdF msg item)item).
{ refine(Yh3L next z ws0 bs pl msg _ item Lpl(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)E))
(eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)E))_ _ Small).
+intros p k a J C;exact(eq_trans(Keep p k a(Inc _ _(or_intror(or_intror J)))C)(f_equal(fun x=>memory x a)E)).
+intros a L0 U;transitivity(memory en a);[|exact(f_equal(fun x=>memory x a)E)].
apply(Keep _ _ a(Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))).
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
}
assert(LiveZ:YaC z ws0 item).
{ pose proof Top as(Hz&AlignZ&CapZ&_&_&_&_&_&_&_&_&BoundsZ&_&_&_&OBz&_).
exists h;split;[change(Yo(Yl z)h);rewrite<-Fw;exact Hz|].
refine(conj AlignZ(conj CapZ(conj _ _))).
- pose proof(proj1(Work _ Wt))as Bound;change(w2n YG)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(YXb z ws0 bs pl msg _ item h DataZ Wz
ltac:(pose proof(BoundsZ bs 80 OBz);lia)
(fun p k J=>proj2(proj2(BoundsZ p k(Inc _ _(or_intror(or_intror J))))))). }
split;[|split;[|split]].
3:{ destruct(YhdF initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YdF msg item)Room M At(proj1 En) (Yzv next en bs tx buf arr msg owns X E W)
(YhVq next en bs tx sources E St)(YWd next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YpT next en bs _ E Rows)FieldsE(YMf next en tx hp0 outer sources D(YDG next next en tx E(YUv next tx))Ts)
(YS3 next en hp0 sources X E R)Floor Pair EmptyEn Run(YuU next en bs tx msg fence first _ E Runtime)Away SizePacket Late)as(regHp&regRows&regPeers&regOwn&RegTop&RegLow&RegPacket&RegMore&Frontier&Registry).
split.
2:{ intros sys top Htop Mark MarkIx NameSys Grow DomSys ByteSys Write world q Q.
pose proof(Yqc z t ws0 item LiveZ(f_equal(@Yy HostMemory.HostMemory)Exit)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
assert(Hreg:Yo t regHp).
{ change(Yo(Yl t)regHp);rewrite Exit;exact(proj1 RegTop). }
unfold Yo in Hreg,Htop;rewrite Hreg in Htop;injection Htop as<-.
pose proof(YhcM initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
Room M At(proj1 En) (Yzv next en bs tx buf arr msg owns X E W)
(YhVq next en bs tx sources E St)(YWd next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YpT next en bs _ E Rows)FieldsE(YMf next en tx hp0 outer sources D(YDG next next en tx E(YUv next tx))Ts)
(YS3 next en hp0 sources X E R)Floor Pair EmptyEn Run(YMe next en bs tx buf arr E Protected)
(Yh5r next en msg E Headers))as Identity.
pose proof(YwI next ws0 bs pl msg _ X item Data(fun p k J _=>proj1(High p k J)))as CacheX.
destruct(YhcS next en z t sys bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X ws0 item regHp regOwn regRows regPeers
Loop W CacheX Storage E Identity Exit Mark RegTop RegPacket ltac:(lia)Frontier Grow(eq_trans DomSys(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit))
(fun a Bound Ne=>eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)))as(Floors&registry&regions&hpA&_&_&Archive).
split;[exists pl,registry,regions;exact Archive|].
exists initial,next,en,z,sys,ret,pl,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,ws0,regHp.
cbv zeta.
do 28(split;[assumption|]).
split;[reflexivity|split;[exact(proj1 RegTop)|]].
split.
{ exact(YCa next en sys(YFq next en E)
(YCa en z sys IxTrace(YCa z t sys(YFq z t Exit)MarkIx))). }
split;[exact Storage|split;[exact Headers|split]].
{ exact(YhcL next en sys(YhcR next en E)
(YhcL en z sys Identity(YhcL z t sys(YhcR z t Exit)Mark))). }
split.
{ rewrite NameSys.
change(FLOOKUP(globals(Yl t))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite Exit.
pose proof CatalogResult as(_&_&_&_&_&_&_&_&_& (_&NameAfter&_) &_).
exact NameAfter. }
split.
- intros p HeapOld;split;[exact(Floors p HeapOld)|].
destruct Frontier as(bound&_&MaxOld&Age).
refine(N.le_trans _ _ _ _ MaxOld);apply Age.
change(Yo(Yl en)p);now rewrite E.
- refine(conj Grow(conj(eq_trans DomSys(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit))
(conj(eq_trans ByteSys(f_equal(@be 64 HostMemory.HostMemory)Exit))_))).
intros a Bound Ne;exact(eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)). }
refine(Yhcb t z regHp regRows regPeers regOwn tx ws0 item bs pl arr msg packet
Exit _ _ RegTop RegLow RegPacket RegMore Registry).
- exact(Yqc z t ws0 item LiveZ(f_equal(@Yy HostMemory.HostMemory)Exit)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit)).
- destruct DataZ as(_&_&_&_&_&_&Loc&_);exact Loc. }
3:{ intros world q Q.
pose proof(Yqc z t ws0 item LiveZ(f_equal(@Yy HostMemory.HostMemory)Exit)
(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
exact(Yhco z ws0 bs pl msg _ item buf ltac:(lia)DataZ). }
2:{ apply(Yhc8 z t bs Exit).
refine(YhcN initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
Room M At(proj1 En) (Yzv next en bs tx buf arr msg owns X E W)
(YhVq next en bs tx sources E St)(YWd next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YpT next en bs _ E Rows)FieldsE(YMf next en tx hp0 outer sources D(YDG next next en tx E(YUv next tx))Ts)
(YS3 next en hp0 sources X E R)Floor Pair EmptyEn Run(YMe next en bs tx buf arr E Protected)
(Yh5r next en msg E Headers) (Yhc7 next en bs E Storage)ws0 item _ LiveZ).
exact(Yqc next en ws0 item Live(f_equal(@Yy HostMemory.HostMemory)E)
(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)). }
apply(Yhcn z t dir Exit);split.
2:{ exact(YhdO next z dir ws0 item(fun area R0=>Carry area(Yhb6 next en dir E area R0))Live LiveZ Zones). }
destruct Route as(_& (_&FinalCatalog) &_).
refine(YhdS z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)ws0 msg(YdF msg item)item FinalCatalog Order Front Wz DataZ _).
intros c k J;apply(Intervals c k J(proj2 J)).
exact(YhdR en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)ws0 item c k(proj2 Begin)(layout_same next en dir E Layout)
(Yqc next en ws0 item Live(f_equal(@Yy HostMemory.HostMemory)E)
(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)) (proj1 J)). }
refine(YhdQ initial next t w bs pl msg tx arr h old others region ws0 item packet
Lpl ltac:(lia)ltac:(lia)Limit(Work _ Wt)Wt(YwI next ws0 bs pl msg _ _ item Data(fun p k J _=>J))
(fun p k J=>Pkt p k(proj1(High p k J))) (Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))
(fun p k J=>Inc p k(or_intror(or_intror J)))_ _ _(eq_trans Fw(eq_sym Exit))Top).
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)E))).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Exit)(eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)E))).
- intros p k a J C;exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Keep p k a J C)(f_equal(fun x=>memory x a)E))). }
split;[exact(YpT z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End Qc92.
Module Qc93.
Import Q2G Qvm Qqw QcI Qbp7 Qfo Qbp6 Qpp Qxf QZ Qkm Qbok Qb7A Qbnq QeE QU QHn QTT QmA Qc3U QjH Qc3T Qaw9 Qbz Qvx QYk Qb7D Q8G Qb7B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import Qb67 Qc3W Qb72 QaI QaA QY Qar QbF QU QbN QgV QiA Qck QfJ QE3 Qaf SiteTracker Qew Qet Qak QZ Qau5 Qb66 Qbh QZa QJ.
Import alignment.
Import Qc3X Qx2 QfG Qb69 Qbnj QT7 Qatw Qatu Qxz QeE Qcz Qan Qai QaV Qfj.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import Qc3Y Qc3Z.
Import panLang.
Import Qc3a QUK QcJ QfN Qag QTm Qx2 QZa QbA QaQ Qof Qeb Qbq QbQ QaW Qa9 QaO.
Local Abbreviation YUl:=(While outer_guard Ydk).
Import QB8 QMm QBG QOE Qb3 QaI Qas Qaq Qae QgJ.
Import Qc3s Qc3t Qc3v QyD QCs Qvx Qb69 QaR QjH.
 
Import Qard Qc3x Qbnq QA8 Qc3w QwU Qr7 Qaj QeE Qav Qai Qyz Qc49.
Import list.
Import pan_commonProps.
Import Qaz Qca Qcq QeR Qan Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import QT QU Qcq QaD QgU Qd6 QQ Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad Qbh Qa9 QcK Qdc QaW Qa3 Qa7 Qay3 Qfj QvJ Qag Qxz Q7c.
Import QbF QaA ProtectedGlobal Qab QL8 Qb6C Qjs.
Import QaP Q6b QjO Qb6D QDs Qb6E Qb6J Qb6I Q0j Qpr Qaxm Qaxk QpA QrI Qaxj QQe QXC QdB Qb3 QiG QG Qep QBG Qc44 Qaxi Qaxh Qjw Qew Qb69 QfG Qb6A QWw QgV Qar Qhz QeJ QHb QZa QawC QawK Qc45 Qvx Qc4A Qc4G QboG QaV Qb7A Qxm Qbni Qc4F Qc4H QyD QboF QboC QaR QjH.
Import QIM Qc4V Qc4X Qc4U Qc4W QsS Qaz Qc4S Qyz Qx2 QwU Qu4 QsT.
Import QAM Qc4o Qard QA8 QNc Qbd Qbq Qb9 Qas QY.
 
Import Qc4p Qc4r Qc4s Qc30 Qc51 QXU Qc5B QyY Qxq QmY QmA QFP Q8G Qys Qea QcQ Qt6 Qb90 Qvv QgF Qkm QZ Qc8A QOl QbpN QbpM Qc5C Qc8v Qc92 QgT Qc90 Qb8 Qnp Q29.
Definition YhdU(start sys t:state 64 HostMemory.HostMemory)bs arr packet:=
(forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Yba start ws) ->YhdP start t bs arr packet/\exists dir,YlM t dir/\YFj t bs/\Yhca t bs arr packet/\
forall buf,FLOOKUP(globals sys)YbC=Some(ValWord buf) ->YhcU t bs arr packet buf/\forall w q,YaC t w q ->YiK bs buf q.
Theorem YhdV input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address(wanted:word 64->Prop):let seed:=YZu en dir buf packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YPO u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/YgR pl bo a) ->sourceBase<=w2n msg ->Tables en ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA en msg ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Yj2 en bs tx buf arr ->YeZ en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybm en ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->let P:=fun t=>Yh4c bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in((exists h0 o,Yo tailfin h0/\Yia tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(Yo9,ep)=(None,fin) /\Yl tailfin=Yl fin) ->let bytes:=w2n stop-w2n packet in
Y7 tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->memaddrs en=memaddrs tailfin ->be en=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) ->
(forall k,List.In k Yrf ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->YFd en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj en dir 24=Word(n2w 0) ->Yby tailfin msg ->Yb1 tailfin tx ->YwR tailfin bs ->evaluate(Ybm,en)=(None,t) ->exists b final hp0 outer sources,reached Ybm en YbB b/\
evaluate(YbB,b)=(None,final) /\Yl b=Yl en/\
Yia b tx hp0 outer sources/\
((exists h0 o,Yo tailfin h0/\Yia tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->Yau r=32 ->cache_safe_row tailfin r) /\
(
(wanted(pl+n2w 48)%w/\
Yh45 b bs pl tx msg fence first seed/\
forall(_:exists v,Yf8 sources v),Yhal b bs pl msg sources/\
forall mid,reached YbB b YbJ mid ->let Loop:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\Yj2 u bs tx buf arr) /\YbA u msg) /\YmQ b u tx wanted/\Ykd mid u tx in(forall s X,reached YbJ mid(Yi guestFn_idx_start_storage)s ->Done s ->YmA s msg ->Loop X s ->Ydn s bs tx buf arr msg owns X ->YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Ynq s tx addr) ->YVJ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvq s sources) /\
forall t v,evaluate(Yi guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(YgY s t X)t ->Ydn t bs tx buf arr msg owns(YgY s t X) ->YhN t hp0 sources(YgY s t X) ->YW2 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgY s t X)sources)) ->YhdU start sys t bs arr packet/\(YcG en bs ->YcG t bs) /\
YeZ t bs arr/\YhWT en t bs bo/\Yoh b bs bo arr tx buf lo final/\YmQ b final tx wanted/\
((forall a,YgR pl bo a ->wanted a) ->YMG bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t/\
(forall a,wanted a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg(X&Ext&RegE&Work)KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(YhVu tailfin en bs tx msg fence first owns packet bytes Rt(or_intror(conj eq_refl eq_refl))Len Packet Keep Fields0 Em0)as(Fields&Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Sys)as At.
destruct(Y4a en t(YP _ _(proj1 M)_ _ At)Run)as(b&final&x&z&rv&Build&BRun&Frame&Merge&Ex&Eval&Exit&Time).
destruct(YhW6 tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address(cache_safe_row tailfin)Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0&outer&sources&HeapB&WarmB&FitB&Nil&SafeRows&Floor&Pair&Dir&Rows&Inside&Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|split;[exact(fun r I B=>proj1(SafeRows r I B))|]]]]]].
intros Sites.
pose proof(YaO _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(Yf1R en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(Yzv en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
destruct(Yhd6 input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources(w2n hp0-w2n fence)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align(YnT en b msg Frame Stable)Words U P(N.le_trans _ _ _ Cut Ct)
(YMe en b bs tx buf arr Frame Cb)(YpT en b bs _ Frame Rb)BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor(YhTQ en b bs Frame Em)Dir Rows Inside WarmB FitB Seed(Yh49 en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)ltac:(intros q Q;unfold Yo in Q,HeapB;rewrite HeapB in Q;injection Q as<-;lia)Sites BRun)as(Post&Link&Carry&Tx&Obs&ScanLayout).
assert(Empty:YwR final bs).
{ destruct Post as(Z&_&_&_&_&_&St&_);exact(YhVm final bs tx sources St). }
assert(FB:Yb1 b tx).
{ change(Yb1(Yl b)tx);now rewrite Frame. }
unfold lo in L;change(w2n YG)with 2701132496 in L.
destruct(YhdT start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo
Packet M(Yn _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair(fun r I B=>proj2(SafeRows r I B))Len Empty ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)Hi ScanLayout)as(Cache&Result&Gap&MergeIndex&End&Rest).
split;[|split].
{ intros WorkAt;destruct(Cache WorkAt)as(Back&tab&LayoutEnd&HeaderEnd& (Saved&Pending) &BoundEnd).
split;[exact Back|exists tab;split;[exact LayoutEnd|split;[exact HeaderEnd|split;[exact Saved|]]]].
intros other NameOther;rewrite BufKey in NameOther;injection NameOther as<-;exact(conj Pending BoundEnd). }
{ intro Index.
exact(Ynp z t bs Exit(MergeIndex(Ynp final x bs Ex(Link(Ynp en b bs Frame Index))))). }
split;[exact Result|split;[exact(YhWU en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All.
split;[exact(Y5A z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(Yl t)a=memory(Yl en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a(Selected a W))(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a W))).
Qed.
End Qc93.
Module Qc94.
Import Qan Qd6.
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
Import Qaq Qae QZ Qas QG QQ QJ QU.
Open Scope N_scope.
Import QaR QC7 Qa9 Qbq Qbd.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan Qas Qa9 Qaq Qae Qa3 QU QQ QJ Qbh QaR Qbd Qbq QcK.
Import Base.
Import words alignment.
Import QU QZ QQ QJ Qaq Qae Qbh Qa9 Qbd Qbq QcK Qa3 QaR.
Import QC7 Qd6 Qboq QsS Qn0 Qc29 QaD0 QdA Qai.
 
Import Qb9 QgT QjS QaQ QeQ Qcm QaW QaI QY.
Theorem YhdW {F}(start s t:state 64 F)lower rv bs tx packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YoN s ->Ya s(strlit "out")packet ->evaluate(YoN,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y7 s bs tx msg fence first owns ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->YcG s bs ->YcG t bs.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Msg Ext Own R.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&Block&_&_&Group&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:YtC hp).
{ unfold YtC;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhRa start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
destruct R as(h&item&P0& (D&Cell) &R&W).
unfold Yo in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Ya8 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaF record_offset]in Q;congruence. }
subst item.
assert(Off:w2n(packet+n2w 40)%w=w2n packet+40)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
exists top,q;split;[exact Top|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- assert(Slot:w2n(bs+n2w 72)%w=w2n bs+72)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
unfold Yj in*;rewrite Write;[exact Cell|lia|intros Eq;rewrite Eq in Slot;lia].
- apply(YqF t hp top q(proj1 Span));apply(Yeq s t hp q R Dom Byte).
intros b len x Seg[L End].
pose proof Ready as(Base0&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Base0 Wide b len Seg)as(_&_&Roof).
pose proof(Apart packet _ b len Own Seg)as A.
unfold YV in A;apply Write;[lia|intros ->;lia].
Qed.
End Qc94.
Module Qc95.
Import Q7K QlU QdD Qcz Qx2 Qbp7 Qfo Qbp6 Qpp Qxf QZ Qkm Qbok Qb7A Qbnq QeE QU QHn QTT QmA QN Qaf Qbq9 QbqA Qb4n QavW Qe9 Qb2 Qca Qc3T Qvx Q8G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ QG Qaa Qac QT QJ QbT Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaA QY Qar QbF QU QbN QgV Qck QfJ QZ QJ.
Import alignment.
Import Qx2 QfG QeE Qan Qai QaV.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import panLang.
Import Qx2 Qbq.
Local Abbreviation YUl:=(While outer_guard Ydk).
Import QMm Qas Qaq Qae.
Import QyD QCs Qvx QaR.
 
Import QA8 QwU Qr7 Qaj QeE Qav Qai Qyz.
Import list.
Import pan_commonProps.
Import Qca Qan Qb9 Qas Qaq Qae Qys QaA QU Qaa QQ QT QJ QY QaR Qbd Qbq Qar.
Import Base.
Import words alignment.
Import QT QU QQ Qac QJ Qaq Qae.
Import QbF QaA QG QfG QgV Qar Qvx QboG.
Import QyD QaR QsS Qyz Qx2 QwU Qu4 QsT QA8 QNc Qbd Qbq Qb9 Qas QY Qc30 Qxq QmY QmA QFP Q8G Qys Qea Qt6 QZ Qc5W Qc5C QND QaD0 QbN Qr7 QaV Qaj.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
 
Import Qbp9 Qc8A QOl QbpN QbpM Qc93 QaZ Qc94 QgT QaV Qaj Q64 QavY QY.
Definition YhdX {F}(en returned:state 64 F)bs:=w2n YG<=w2n bs ->YcG en bs ->YcG returned bs.
Theorem YhdY input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:let wanted:=scan_words(set_clock k s0)pl bo in
let seed:=YZu en dir buf packet in
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YPO u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached QG.entry_call start YaV beacon ->Ya beacon(strlit "pl")pl ->reached YaV beacon sys_body sys ->Yl sys=Yl beacon ->Ya sys(strlit "target")target ->Y8i sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->reached sys_body sys Yfb en ->Ya en(strlit "out")packet ->evaluate(Ybm,en)=(None,t) ->evaluate(YoN,t)=(Some(panSem.Return rv),last) ->Yl returned=Yl last ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Tables en ->Yj2 en bs tx buf arr ->YeZ en bs arr ->reached sys_body sys Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) ->let P:=fun t=>Yh4c bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in((exists h0 o,Yo tailfin h0/\Yia tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(Yo9,ep)=(None,fin) /\Yl tailfin=Yl fin) ->let bytes:=w2n stop-w2n packet in
96<=bytes ->w2n msg+176<=w2n packet ->YFd en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj en dir 24=Word(n2w 0) ->Yby tailfin msg ->Yb1 tailfin tx ->YwR tailfin bs ->exists b final hp0 outer sources,reached Ybm en YbB b/\
evaluate(YbB,b)=(None,final) /\Yl b=Yl en/\
Yia b tx hp0 outer sources/\
((exists h0 o,Yo tailfin h0/\Yia tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->Yau r=32 ->cache_safe_row tailfin r) /\
((wanted(pl+n2w 48)%w/\
Yh45 b bs pl tx msg fence first seed/\
forall(_:exists v,Yf8 sources v),Yhal b bs pl msg sources/\
forall mid,reached YbB b YbJ mid ->let Loop:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\Yj2 u bs tx buf arr) /\YbA u msg) /\YmQ b u tx wanted/\Ykd mid u tx in(forall s X,reached YbJ mid(Yi guestFn_idx_start_storage)s ->Done s ->YmA s msg ->Loop X s ->Ydn s bs tx buf arr msg owns X ->YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Ynq s tx addr) ->YVJ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvq s sources) /\
forall t v,evaluate(Yi guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(YgY s t X)t ->Ydn t bs tx buf arr msg owns(YgY s t X) ->YhN t hp0 sources(YgY s t X) ->YW2 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgY s t X)sources)) ->YhdU start sys t bs arr packet/\YPR sys returned rv bs pl rows n bo arr cell/\YhdX en returned bs/\(forall a,wanted a ->memory t a=memory en a)).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal
Run Cut Tail Name Inc Mark Last U P Init Cb Rb
After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(Yeud sys bo arr pl rows n bs cell Pair)as Prior.
destruct(YeH1 input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet
D Out Site U P Cut Run Prior Cell Tail Name)as(Early&_).
destruct(Yh5g input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh5j sys after tailfin en a2 f2 b2 child c2 packet p2(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Out Site))After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
 
assert(Rt:Y7 tailfin bs tx msg fence first owns).
{ destruct Init as(X&_& ((TablesE&_) &_) &_).
pose proof TablesE as(_&_&_&_&_&_&_&BL0&TL0&MF0&_).
refine(Yh4D en tailfin bs tx msg fence first owns packet bytes TablesE(or_intror(conj eq_refl eq_refl))Len ltac:(lia)ltac:(lia)Packet
ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)_ _ _(eq_sym Dom) (eq_sym Byte)
(fun a Outside=>eq_sym(Keep a Outside))).
all:symmetry;apply Keys;cbn;tauto. }
assert(Stable:YbA en msg/\w2n dir<=w2n buf).
{ destruct Init as(X&_& ((TablesE&Catalog) &Span&_) &_).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:Yby en msg).
{ refine(Yrv tailfin en msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YB in Within;rewrite Yq in Within by lia;lia. }
exact(Yeow en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE(proj1 W)(proj2 W)).
- destruct Catalog as(h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&ix&Nix&_&Ready&_) &_).
pose proof(Span h ix H Nix Ready(Yx ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable&DirBuf).
assert(Here:reached sys_body sys Ybm en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(YaO _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(YhX3 input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target
D Beacon Local First Frame ltac:(lia)U P Target Here Prior Geo)as(nib&Ni&PL&BO&BOend&Fields).
assert(KB:FLOOKUP(globals en)YbC=Some(ValWord buf)).
{ rewrite(YVW sys en _(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Out Site))Here).
exact(system_builder_key _ _ _ _ _ _ Geo). }
destruct Geo as[BufKey Ord Bound Buf Align Bend Floor].
pose proof(proj1 Ord)as O.
pose proof Prior as((BsG&_) & (idx&hp&key&j&bl&tab&_&_&_&_&_&_&_&Arr&_&BG&_&Sp&_) &_).
rewrite BsG in BG;injection BG as<-.
assert(DirLow:floor<=w2n dir).
{ destruct Cat as(hc&pts&rs&zs&os0&fs0&ix&Hc&Dir&Blocks&Trans&GroupC&StrongC&Apart&N0&Width0&Low0&Ready0&Area&Scratch0&Spec&Floors&_);exact(proj1 Floors). }
assert(Ms:sourceBase<=w2n msg).
{ pose proof Rt as(_&_&_&_&_&_&_&BL&TL&MF&_).
assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
pose proof(proj1(proj2(Fields(pl+n2w 48)%w(or_introl eq_refl))))as Low.
rewrite Yq in Low by(pose proof(w2n_lt bs);lia).
assert(Wide:forall a,wanted a ->(104<=w2n a/\w2n a+8<=floor) /\
YfA owns(N.max(w2n nib+64)(w2n YG))bs arr buf a).
{ intros a[Old|(L&S&Nib)];[exact(Fields a Old)|].
specialize(Nib nib).
rewrite<-(Ykk input ctxt s0 k sys Ybm en D(Yn _ _ _ _ _ _ Out Site)Here)in Nib.
specialize(Nib Ni).
assert(104<=w2n YG)by(vm_compute;discriminate).
unfold YfA;split;[lia|].
split;[lia|split;[lia|split;[left;lia|split;[left;lia|]]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;left;right;right;right;right;right;split;reflexivity.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Selected:forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/YgR pl bo a).
{ intros a W;pose proof(proj1(Wide a W));destruct W as[H0|[H0 _]];[right;exact H0|left;lia]. }
destruct(YhdV input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted
D(Yae _ _ _ D)Out(Yn _ _ _ _ _ _ Site Here)ltac:(lia)DirBuf Ord ltac:(lia)PL BO BOend(fun a W=>proj1(Wide a W))Selected Ms Init KB Ni ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bend Align Stable(fun a W=>proj2(Wide a W))U P ltac:(lia)Cb Rb Arr Buf Floor(Yn _ _ _ _ _ _ Out Site)Here BufKey O ltac:(lia)Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)as(b&final&hp0&outer&sources&Build&BRun&Fr&Dir&Nil&SafeRows&End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|split;[exact SafeRows|]]]]]].
intros Sites;destruct(End Sites)as(CacheMark&Index&Rows&Output&_&_&Post).
destruct(Post(fun _ W=>or_introl W))as(Catalog&Words).
split;[exact CacheMark|split].
{ exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _(conj Journal(conj Early(conj Packet(conj _(conj Rows(conj Output(conj(fun a H=>Words a(or_introl H))Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia. }
split;[|exact Words].
intros Sponge Next.
assert(Visit:reached sys_body sys YoN t)by(eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya t(strlit "out")packet)by(unfold Ya;rewrite(YhL _ _ _ _ Inc);exact Name).
pose proof(YaO _ _ _ _ Visit)as VisitTime;rewrite Run,Mark in VisitTime;cbn[snd]in VisitTime.
assert(EntryMap:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
apply(Ynp last returned bs Last).
exact(YhdW start t last lower rv bs tx packet stop msg fence first _ Sponge EntryMap(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Visit))OutM Mark ltac:(lia) (proj1 Catalog)Packet
ltac:(unfold bytes in Len;lia) (or_intror(conj eq_refl eq_refl))(Index Next)).
Qed.
End Qc95.
Module Qc96.
Import Qb88 Qb87 Qb86 Qan Q7K QlU QdD Qcz Qx2 Qbp7 Qfo Qbp6 Qpp Qxf QZ Qkm Qbok Qb7A Q8G Qbnq QU QHn QTT QmA Qe7 Q8N QkD QbK Qb5S QbRC QbQG Qp6 Qc20 Qb81 QEI QEd Qag QeE QbP Q62 Qc89 Qb83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbF Qc0 Qar Qeg Qb4 Qai QbT QbN Qe9 QY QaK QU QaF Qac QN QT QJ QG Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb4Z Qbpw QaK Qb4 Qb52 Q6H.
Import Qc20 Qxq FrameIterationWork QaJ QmY Qhr Qb5K.
Import QN Qb4n Qe9 Qb2 Qc3T Qvx Q8G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QG Qac QT QJ QbT.
Open Scope N_scope.
Import QaA QY Qar QbF QU QbN QgV Qck QfJ QJ.
Import alignment.
Import Qx2 QfG Qai.
Import panLang.
Import Qx2 QMm Qae.
Import QyD QCs Qvx QaR.
 
Import QA8 QwU Qr7 Qai Qyz.
Import list.
Import pan_commonProps.
Import Qae Qys QaA QU QT QJ QY QaR Qar.
Import Base.
Import words alignment.
Import QT QU Qac QJ Qae.
Import QbF QaA QG QfG QgV Qar Qvx QboG.
Import QyD QaR QsS Qyz Qx2 QwU Qu4 QsT QA8 QY Qc30 Qxq QmY QmA Q8G Qys Qea Qt6 QND QaD0 QbN Qr7.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB Qc5U Qc5Y.
 
Import Qb5W Qc33 Qaf QTK Qdw QaiB Qc5Z Qca Qan QG Qaa Qab Qaj Qb5l Qcr Qr2 Qb80 QaV Qc5b Qav Qay9 Qc5X Qbq9 QbqA Qvv QaW QaQ QZ Qaq Qc5c QEd Qb7p Qc5P Qc8A QOl QbpN QbpM Qas Qc95 QmY QQ Qac.
Theorem YhdZ input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV beacon ->Ya beacon(strlit "pl")pl ->YyB YkW beacon sys ->reached QG.entry_call start sys_body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before mark last packet tx log buf dir floor fence first target stop address,YMB after tx log address/\fresh_keep_h sys after tx/\
Ya after(strlit "msg")msg/\Yby after msg/\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached sys_body sys Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached sys_body sys Yfb before/\Ya before(strlit "out")packet/\
evaluate(Ybm,before)=(None,mark) /\evaluate(YoN,mark)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
Ya sys(strlit "target")target/\system_builder_geometry sys bs tx arr buf floor/\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let wanted:=scan_words start pl bo in
let FrameOK:=YePP dir buf sys before \/Yf1B start sys lower dir buf in
let Shared:=(FrameOK \/YePP dir buf sys tailfin) /\YeZ tailfin bs arr/\YwR tailfin bs in
let Common:=Shared/\Yby tailfin msg in
let Inv:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
let Goal:=Qc93.YhdU start sys mark bs arr packet/\YPR sys fin rv bs pl rows n bo arr cell/\YhdX before fin bs/\(forall a,wanted a ->memory mark a=memory before a)in(exists launch launched head endrun ret,reached Yay after Yce launch/\
evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\
YjR launch child/\YF launch child/\YaT launch bs tx msg fence first owns/\
reached Yce launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),endrun) /\
Yl tailfin=Yl endrun/\YGp head tx log address/\
YaT head bs tx msg fence first owns/\Inv head/\(Ycl head/\(forall ev,YF head ev ->Yad head ev) /\Y4c head/\((forall ev,YF head ev ->Ydw head ev) /\YIA head) /\(forall ev,YF head ev ->Yj head ev 112=panSem.Word msg)) /\YrE msg tx head/\YhWs head tx/\lower<=clock endrun/\
(forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) /\
let Live:=Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in((forall x y,reached driver head Ybu x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybu,x)=(None,y) ->lower<=clock y ->Yew8 head x y ->~YewP x ->Inv x ->Ycl x ->driver_orders bs pl bo msg tx head x ->Live x ->((Inv y/\driver_orders bs pl bo msg tx head y) /\Yew1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)y) /\(Ya y(strlit "go")(n2w 0) \/Ycl y/\Live y)) ->
(forall x y(op:word 8),reached driver head YA x ->eval x Yaq=Some(ValWord(w2w op)) ->~YeK x op ->evaluate(YA,x)=(None,y) ->lower<=clock y ->Inv x ->Ycl x ->driver_orders bs pl bo msg tx head x ->Live x ->(Inv y/\driver_orders bs pl bo msg tx head y) /\Ycl y/\(~Yevq x ->Live y)) ->Inv tailfin/\Inv before/\YrE msg tx tailfin/\Yf1r sys lower pl bo/\
(forall a,Yf2A head bs pl bo a ->memory endrun a=memory head a) /\
Yew1 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)tailfin) /\
((exists ep fin0,mapped ep/\Yh4c bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\evaluate(Yo9,ep)=(None,fin0) /\Yl tailfin=Yl fin0) ->Inv tailfin ->Inv before ->Common ->Yb1 tailfin tx ->exists b final hp0 outer sources,reached Ybm before YbB b/\
evaluate(YbB,b)=(None,final) /\Yl b=Yl before/\
Yia b tx hp0 outer sources/\
((exists h0 o,Yo tailfin h0/\Yia tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->Yau r=32 ->cache_safe_row tailfin r) /\
((wanted(pl+n2w 48)%w/\
Yh45 b bs pl tx msg fence first(YZu before dir buf packet) /\
forall(_:exists v,Yf8 sources v),Yhal b bs pl msg sources/\
forall mid,reached YbB b YbJ mid ->let Loop:=fun X u=>YkB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u/\Ydn u bs tx buf arr msg owns X/\YhN u hp0 sources X/\YlX u bs bo buf(Ydp sources) /\Yj2 u bs tx buf arr) /\YbA u msg) /\YmQ b u tx wanted/\Ykd mid u tx in(forall s X,reached YbJ mid(Yi guestFn_idx_start_storage)s ->Done s ->YmA s msg ->Loop X s ->Ydn s bs tx buf arr msg owns X ->YW2 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)YbC=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->Ynq s tx addr) ->YVJ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(Yvq s sources) /\
forall t v,evaluate(Yi guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(YgY s t X)t ->Ydn t bs tx buf arr msg owns(YgY s t X) ->YhN t hp0 sources(YgY s t X) ->YW2 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgY s t X)sources)) ->Goal))).
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhTZ input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&Frame&Pair).
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Y6o sys fin rv(YP _ _ C0 _ _ Root)Run)as(ptr&Operand).
destruct(Ydb7 input ctxt s0 k sys lower ptr D Root Operand Cut U P)as(out&si&pl' &bs' &hp&_&_&Out&Site&_).
destruct(YhX1 input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv
D Beacon First Frame Out Site U P Time Run Pair Cell)as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&At&Child&Tail&Name&Both&End&Clock&Target&Geo&Packet&Span96&Publish&TxKeep&Branch).
assert(Len:96<=w2n stop-w2n packet)by lia.
rewrite system_incorporate_shape in Both.
destruct(YaD Ybm YoN _ _ _ eq_refl Both)as(mark&Inc&Mark).
exists after,tailfin,child,msg,before,mark,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
split;[exact Journal|split;[exact At|split;[exact Child|]]].
split;[exact Tail|split;[exact Name|split;[exact Inc|split;[exact Mark|]]]].
split;[exact End|split;[exact Clock|split;[exact Target|split;[exact Geo|]]]].
split;[exact Packet|split;[exact Span96|]].
intros owns wanted FrameOK Shared Common Inv Goal.
destruct(Yh5g input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh5j sys after tailfin before a2 f2 b2 child c2 packet p2(YP _ _ C0 _ _ Root)At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
assert(Build:Inv before ->FrameOK ->Yj before dir 24=Word(n2w 0) /\YePM(fun _ _=>False)buf dir buf before/\YBo before).
{ intros(_& (hpB&parts&recs&zones&os&fs&ix&_& (_&Acc&_) &_) &_)Ok.
exact(YhX8 input ctxt s0 k beacon sys before fin rv lower dir buf
D Beacon Entry Root U P Time Run Tail(system_builder_key _ _ _ _ _ _ Geo)Acc Ok). }
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(InitScan:Inv before ->Yb1 tailfin tx ->Yby tailfin msg ->Yj before dir 24=Word(n2w 0) ->YePM(fun _ _=>False)buf dir buf before ->YBo before ->let X:=YZu before dir buf packet in
YPO before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\
Ydn before bs tx buf arr msg owns X).
{ intros Published Fields Warm Zero Slab Pairs.
pose proof(proj1 Published)as(_&_&_&_&_&_&_&_&TF&_).
assert(Bs:88<=w2n bs)by(pose proof Prior as((_&PlLow&Lo&_) &_);lia).
apply(YhX7 sys before bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns
Published Pairs Geo Bs(or_intror(conj eq_refl eq_refl))Len Packet);[| |exact Zero|exact Slab].
- apply(YhK tailfin before tx Fields).
intros spec I;pose proof(YCz spec I).
unfold Yj;apply TxKeep;unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
- pose proof(w2n_lt stop).
refine(Yrv tailfin before msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YB in Within;rewrite Yq in Within by lia;lia. }
destruct Branch as(launch&launched&head&endrun&ret&Visit&Launch&Quiet&Active&Group&Head&Drive&E&Seed&Joint&Placed&Orders&Marks&_).
pose proof(Yf1k head bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Joint)as Initial.
exists launch,launched,head,endrun,ret.
split;[exact Visit|split;[exact Launch|split;[exact Quiet|split;[exact Active|split;[exact Group|]]]]].
split;[exact Head|split;[exact Drive|split;[exact E|split;[exact Seed|split;[exact(proj1 Joint)|split;[exact Initial|]]]]]].
assert(EndTime:lower<=clock endrun).
{ pose proof(YaO _ _ _ _ At)as T;rewrite Run,Child in T;cbn[snd]in T.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Visit Head))as R.
rewrite Child,Drive in R;cbn[snd]in R;lia. }
split;[exact Placed|split;[exact Orders|split;[exact Marks|split;[exact EndTime|]]]].
assert(Low:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sp;lia).
pose proof(YgAt bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head owns(proj1 Joint)(fun _ _ W=>or_introl W)Low Seed)as Packets.
split;[exact Packets|].
intros Live;split.
{ intros Done Step.
assert(B80:w2n bs+80<=w2n log)by exact(YhRK input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log
D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_&Addr&AfterLog&_).
assert(LS:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head))as Seen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Yf1o head endrun ret lower bs pl rows n bo arr tx log buf cell dir floor
msg fence first owns address(w2n packet+96) (driver_orders bs pl bo msg tx head)Low B80 AfterLog Addr LS(fun _ _ W=>or_introl W)
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Seen))Initial(conj Orders(fun _ _=>eq_refl)) (proj1 Placed)
(Yf2D bs pl bo msg tx head)
(fun x y hp _ _ H Keep G=>Yf2E head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Keep(proj1 G))Done Step Drive EndTime)as((EndInv&EndOrders&Early) &Returned).
pose proof(Yf1m endrun tailfin bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E EndInv)as Final.
assert(Cs:code sys=Yh)by exact(YP _ _ C0 _ _ Root).
assert(Kt:keeps_key(Yag true)Yhr Yay=true)by(vm_compute;reflexivity).
assert(St:FLOOKUP(globals before)(Yag true)=FLOOKUP(globals tailfin)(Yag true)).
{ rewrite(proj1(YePR sys before _ Cs Tail)).
rewrite(Yar _ _(proj1 system_keeps_builder_globals)(Yay,after)(YP _ _ Cs _ _ At)Kt _ _ Child).
symmetry;exact(proj1(YePR sys after _ Cs At)). }
assert(Mt:mapped tailfin)by exact(YQ _ _ _ _ Child(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)).
pose proof(Yhaj tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
Mt Final Packet(or_intror(conj eq_refl eq_refl))Len Dom Byte Keep Keys St)as Published.
split;[exact Final|split;[exact Published|split;[exact(Y76 msg tx endrun tailfin(f_equal(@memory _ _)E)EndOrders)|]]].
split;[|split;[exact Early|];exact(Yew2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)endrun tailfin E Returned)].
exact(Yf1t input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv head endrun ret
D Beacon First Frame Out Site U P Time Run(Yeud sys bo arr pl rows n bs cell Pair)Cell Seen Drive(fun a W=>Early a(or_introl W))). }
intros Result Final Pub((SlabCase&Rows&Em) &Warm)Fields.
pose proof(Yhai tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(proj1 Final)(proj1(proj2 Final))Packet(or_intror(conj eq_refl eq_refl))Dom Byte
ltac:(intros h H a _ Ap;apply Keep;intros i I E0;subst a;pose proof(w2n_lt stop);rewrite Yq in Ap by lia;lia)Rows)as Rb.
assert(Ok:FrameOK).
{ destruct SlabCase as[Ok|Old];[exact Ok|left].
pose proof(proj1 Final)as(_&_&_&_&_&_&_&_&TxEnd&Fence&_).
pose proof(w2n_lt stop);pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
intros a Lo Hi;rewrite Keep;[exact(Old a Lo Hi)|].
intros i I E0;subst a;rewrite Yq in Hi by lia;lia. }
destruct(Build Pub Ok)as(Zero&Slab&Pairs).
pose proof(InitScan Pub Fields Warm Zero Slab Pairs)as Scan.
destruct Pub as(_&Cat& (Cb&_)).
exact(YhdY input ctxt s0 k out beacon sys before mark tailfin last fin after
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower first(n2w 0)address target rv child
D Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Time Tail Name Inc Mark End U P(ex_intro _ _(conj(fun _ _ I=>I)Scan))Cb Rb At Child(or_intror(or_intror Result))Len Packet Cat Zero Warm Fields Em).
Qed.
End Qc96.
Module Qc97.
Import QdR.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaB Qpp Qxf Qxz Q7c Qarz QeE QT Qb7A QU QuP QaN QQ QLz Qab QJ Qac Qfc QN QaY Qaq QcJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation Yqr:=(Yi guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yi guestFn_idx_start_storage).
Import Qboj ProtectedGlobal.
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Local Definition complete p:=forall s t rv,reached index_body en p s ->Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->(globals t=globals s/\Yh3P buf s t) \/Yh3Q en buf t rv.
Local Lemma complete_key p q:YBQ p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaD _ _ _ _ _ Fall Run)as(u&Put&Tail).
destruct(YLJ s u buf p Piece(proj1 Ms)K Fit Put)as(Loc&Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))ltac:(unfold Ya;rewrite Loc;exact A)ltac:(unfold Ya;rewrite Loc;exact K)Tail)as[(Global&D&B&Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom&_&Byte&_).
split.
- rewrite Global;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ s u _(proj1 Ms)Put).
destruct Piece as[->|[->| ->]];reflexivity.
- split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.
Local Lemma complete_lookup retshape args g e:complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq3 true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yi guestFn_htab_get).
pose proof(Yx2(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Ye7M _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
split;[exact(f_equal(@globals 64 F)E)|].
exact(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(Ye7K true index_body en pre last addr buf rv(proj1 M)Visit
ltac:(unfold Ya;rewrite Loc by discriminate;exact A)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Body)as(g0&mid0&u&z&val0&_&_&_&_&AtU&_&KB&Alloc&Ez&Cz&_).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.
Theorem Yhda t rv:Ya en(strlit "addr")addr ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
(globals t=globals en/\Yh3P buf en t) \/Yh3Q en buf t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(YDD _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
change(FLOOKUP(globals en)YbC=Some x)in Read;rewrite Key in Read;injection Read as<-.
assert(Ex:Yl t=Yl last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q);
[|destruct(P st last rv Visit ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity])Tail)as[(Global&D&B&Keep)|(u&z&Au&Ku&Ev&Ez&Cz)]]end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold YBQ;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj Global(conj D(conj B Keep))).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.
End Qc97.
Module Qc98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qdh Qoh Qep Qjs QBD Qhz Qaq QQ Qae QdW.
Open Scope N_scope.
 
Lemma Yhdb {F}(s t:state 64 F)h top dir parts records zones(old next:word 64->N->Prop):YcM s h dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yo t top ->w2n h<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,Yen s h dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a) ->
(forall p k,old p k ->Ycx parts records zones p k) ->
(forall p k,next p k ->old p k \/ (w2n h<=w2n p/\24<=k/\w2n p+k<=w2n top)) ->exists more,Ypc h parts records zones more records zones/\
YcM t top dir more records zones/\
forall p k,next p k ->Ycx more records zones p k.
Proof.
intros Cat M D B Pt Grow Name Keep Prev Origin.
destruct(N.le_gt_cases(w2n h+24)(w2n top))as[Large|Small].
- exists(Ypn parts h top);split.
+split;[intros b l P;now left|split;[intros ad R;now left|intros b l R;now left]].
+split;[exact(Yps s t h top dir parts _ records zones Cat M D B Pt Grow(or_intror(conj eq_refl Large))Name Keep)|].
intros p k J;destruct(Origin p k J)as[Old|(Low&Wide&End)].
*destruct(Prev p k Old)as((b&l&P&A) &Rest).
split;[exists b,l;split;[now left|exact A]|exact Rest].
*destruct Cat as(_&_&_&Fit&_&Lists).
destruct Lists as[_ Rows _ _ _ Limit].
split;[exists h,(w2n top-w2n h);split;[right;auto|lia]|split].
-- intros ad R;destruct(Rows ad R)as(b&l&S&U&V).
pose proof(Fit b l S);left;lia.
-- intros ad j b l R Z;pose proof(Limit ad j b l R Z);left;lia.
- exists parts;split;[apply Y26|split].
+exact(Yps s t h top dir parts _ records zones Cat M D B Pt Grow(or_introl eq_refl)Name Keep).
+intros p k J;destruct(Origin p k J)as[Old|(Low&Wide&End)];[exact(Prev p k Old)|lia].
Qed.
End Qc98.
Module Qc99.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import QHb Qaq Qkm.
Lemma Yhdc {F}(s t:state 64 F)bs tx msg fence first hp stop(owns X:word 64->N->Prop)
(oldParts next:word 64->N->Prop):Y7 s bs tx msg fence first(fun b n=>owns b n \/oldParts b n) ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yjy s bs tx msg owns X ->Yb9 X s t ->
(forall p k,next p k ->oldParts p k \/ (88<=w2n p/\24<=k/\w2n hp<=w2n p/\w2n p+k<=w2n stop)) ->Y7 t bs tx msg fence first(fun b n=>owns b n \/next b n).
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
intros Stop Al Span BG TG Dom Byte Cover Kept Origin.
assert(Small:Yc1 s hp owns((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd&Gap).
split;[exact Rd|intros u k b n J;exact(Gap u k b n(or_introl J))]. }
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp old fresh warm Ptr Block Tx Warm Small a C)as(p&l&J&W);exact(Kept p l a J W). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|]].
-- pose proof(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byte(fun r b len a I Seg W=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg W))))))))))as After.
split;[|exact(proj2 After)];intros r I;destruct(proj1 After r I)as(Rd&Gap).
split;[exact Rd|intros p k q l[J|J]S].
++exact(Gap p k q l(or_introl J)S).
++destruct(Origin p k J)as[Prev|(_&_&Low&_)].
**exact(Gap p k q l(or_intror Prev)S).
**destruct(proj1(proj1 Gr r I))as(Base&_&Wide&Live).
pose proof(Ycw s hp _ _ _ _ Live Base Wide q l S).
right;lia.
-- intros b len[J|J].
++pose proof(Bounds b len(or_introl J));lia.
++destruct(Origin b len J)as[Old|New];[pose proof(Bounds b len(or_intror Old))|];lia.
Qed.
End Qc99.
Module Qc9A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpp Qxf Q7K QbP Qar Qep QbF QboG Qyz QBn QjH QaR Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc8D QOT Qfo QNc QsT Qbp3 QIk QAM.
Import Qc98 Qc99 Qb6X QdW QboV Qkm QHb Qad QQ Qb4S Qa3 Qcj Qb9.
Import list.
Definition Yhdd {F}(s:state 64 F)dir(X Y:word 64->N->Prop)h parts records zones:=
(forall b n,Yen s h dir parts records zones b n ->X b n) /\
(forall p k,Y p k ->Ycx parts records zones p k) /\
forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->Yaw Y ix.
Lemma Yhde {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)h top(X old next:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u(Y:word 64->N->Prop)extra=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun b k=>owns b k \/Y b k)extra in
mapped s ->Reg s old(Yhdd s dir X old) ->Yo s h ->Yo t top ->aligned 3 top ->w2n h<=w2n top<=w2n Yz ->Yjy s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->forall b n,YZ ix b n ->X b n) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->Yb9 X s t ->
(forall p k,next p k ->old p k \/ (88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)) ->Reg t next(fun hp ps rs zs=>(forall p k,next p k ->Ycx ps rs zs p k) /\
forall ix,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)) ->YaB t hp ix ->Yaw next ix).
Proof.
intros owns Reg M(Rt&Catalog)H P Al Span Cover Ic Names D B Keep Origin.
split.
- exact(Yhdc s t bs tx msg fence first h top owns X old next Rt H P Al Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))D B Cover Keep Origin).
- assert(Pre:YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yhdd s dir X old)).
{ split;[exact(Yej s bs tx msg fence first _ _ Rt(fun _ _ J=>or_introl J))|exact Catalog]. }
destruct Catalog as(hp&a&r&z&os&fs&index&Ptr&_&_&_&_&_&_&Name&_&_&Rd&_).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
refine(proj2(Yez1 s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first h top X _(fun hp ps rs zs=>(forall p k,next p k ->Ycx ps rs zs p k) /\
forall ix,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)) ->YaB t hp ix ->Yaw next ix)M Pre H P Al Span Cover _ Ic Names D B Keep)).
intros parts records zones o f(Read&Prot&Gap)Dir _ _ _ _.
destruct(Yhdb s t h top dir parts records zones old next Dir M D B P(proj1 Span)
(Names _(or_intror(or_intror(or_introl eq_refl)))) (fun p l J a=>Keep p l a(Read p l J))Prot
ltac:(intros p k J;destruct(Origin p k J)as[O|N0];[now left|right;lia]))as(more&Growth&Cat&Safe).
exists more,records,zones;split;[exact Growth|split;[exact Cat|split;[exact Safe|]]].
intros ix N0 R.
rewrite Names,Name in N0 by(cbn;tauto);injection N0 as Eq.
assert(After:YaB t top index).
{ pose proof Rd as(Base&W&Wide&Live).
refine(conj Base(conj W(conj Wide _))).
refine(YfL s t h top _ _ _(table_lanes index)_ Live(proj1 Span)W eq_refl D B _).
intros b len x J;exact(Keep b len x(Ic index Name Rd b len J)). }
assert(index=ix)by(exact(Ya8 t top top index ix(YaQ t top index After)(YaQ t top ix R)Eq)).
subst ix;intros p k q l J S;destruct(Origin p k J)as[Old|(_&_&Low&_)].
+exact(Gap index Name Rd p k q l Old S).
+right;exact(N.le_trans _ _ _(Yeto s h index Rd q l S)Low).
Qed.
End Qc9A.
Module Qc9B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QboJ QbNb QbP Qar Qd8 Qep QdW QbF Qb9 QjH QiI Qn0 Qbh Qaq Qas Qkm Qaxn Qae Qcj.
Open Scope N_scope.
Import alignment.
Import QboV Qc9A QHb.
Theorem Yhdf {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->Yh2m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Y8v msg st item in
Yh2R s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun X=>YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(Yhdd s dir X Y) /\YEb s h buf X/\Yaw X item/\Yaw(YZ st)item).
Proof.
intros L PL B O A K F0 H(Named&Size&Live&Loc&Gap&Order&Runtime&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&
(Heat&Shield&Clear) &Last).
assert(hp=h)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns Y.
pose proof(YdY s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top&os&fs&ws&P&_&_&Bt&Tf&Fm&_&_&_&_&Block&Tx&Warm&Gr&_).
assert(top=h)by(unfold Yo in P,H;rewrite H in P;now injection P);subst top.
set(X:=Yh2N s h bs tx msg pl bo owns dir parts records zones ix).
split.
{ split;[exact Runtime|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros b len C;do 5 right;left;exact C|exact(conj Shield Clear)]. }
assert(Disjoint:forall b len p k,X b len ->Y p k ->YV b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low&Tx0&Msg&Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YV in*;lia.
- destruct(Shield p k J)as(Cov&Rec&Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YCc s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YV in*;lia.
- pose proof(Clear ix N R p k b len J I);unfold YV in*;lia.
- assert(oo=os)by(apply(Yhx s h h bs _ _ _ B0 Block);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(Yhx s h h tx _ _ _ T0 Tx);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(Yhx s h h msg _ _ _ W0 Warm);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YV in*;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP&EndP)|High].
+assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Ya8 s h h index ix(YaQ s h index Ready)(YaQ s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YV;lia.
*pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Yu2 s h dir parts records zones floor Cat Floor b len D);right;lia.
*pose proof(YRp s h index R b len I);right;lia.
*pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq&_&Wq&Rq).
pose proof(Ycw s h _ _ _ _ Rq Bq Wq b len S).
unfold YV in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.
Lemma Yhdg {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=Y8v msg st item in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->Yh2m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->exists X,YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(Yhdd s dir X Y) /\
YEb s h buf X/\Yaw X item/\
(forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YV b len buf 64) /\
Yjy s bs tx msg owns X/\
(forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s h ix ->forall b n,YZ ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H R.
destruct(Yh2S s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H(Yhdf s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H R))as(X& (Reg&Live&Gap&_) &Bounds&Cover&_&Ic&_).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End Qc9B.
Module Qc9C.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QboZ QbP Qxz Qar Qcs QT Qag Qav QbF Qan Qaj QfX QQ Qcz Qab Qai Q2M Qao QJ Qac Qcn Qaa Qaq Qas QG Qaqh Qb9F Qars Qae Qad.
Open Scope N_scope.
Import QbNT Qb8 Qaxl QbnV Qpp Qxf QbT1 Qb7A Qa3 QbNb QcF.
Import Qc9B Qc9A QboV Qboj QbqD Qboa Qkm.
Theorem Yhdh input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yba start ws ->YbX s hp ws item ->Yg9 s ws bs pl msg X item ->Yh2m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
Yh2m t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next/\
YbX t top ws next/\Yg9 t ws bs pl msg(YgY s t X)next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in SB;lia).
destruct(Yhdg s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)as(Y&Reg&_&Away&Bounds&Cover&Ic).
destruct Res as(Named&Size&Live&Loc&Gap&Order&_).
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&Tx&FM&MF&FH&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YwI s ws bs pl msg X(YdF msg item)item Data(fun p l J _=>J))as Exact.
destruct(Yh5o input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit
Nib ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live hp H)ltac:(intros p l J;pose proof(proj1(Order p l(or_introl J)));lia)Work Ready Exact Gap Run Time)as(top&next&P&Al' &Span&Name' &Live' &Gap' &WC&DM).
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|].
pose proof Data as(_&_&_&_&_&_&_&InX).
refine(YwI t ws bs pl msg _ _ next DM _).
intros p l _[J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_&_&_&_&_&_&Loc' &Origin).
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold Yo in Pt,P;rewrite P in Pt;injection Pt as<-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+intros p l[J|J];[exact(Order p l(or_introl J))|].
destruct(Origin p l J)as[Old|(_&_&From&_)].
*exact(Order p l(or_intror Old)).
*pose proof(From hp H);unfold YV;lia.
+assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yhde s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y(Y8v msg st item)(Y8v msg st next)Ms Reg H P Al' Span Cover Ic _ D Byte _ _).
*intros key In;pose proof ProofBatch0104.Qboa.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
*pose proof(YF7 input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q&E);destruct(Bounds p l J)as(F&W&End&Front&_).
apply(Yf5T input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time].
*intros p l[J|J];[left;now left|].
destruct(Origin p l J)as[Old|(Q&W&From&To)];[left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End Qc9C.
Module Qc9D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpp Qxf Q7K QbP Qar Qep QbF QboG Qyz QBn QjH QaR Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc8D QOT Qfo QNc QsT Qbp3 QIk QAM.
Import Qc98 Qc99 Qb6X QdW QboV Qkm QHb Qad QQ Qb4S Qa3 Qcj Qb9.
Import list.
Import Qc9A Qc9B Qb4R Qxz Qab QU Qaa Qev QG QJ Qag Qb6D Qb7A QcF.
Import SourceSemantics.
Open Scope N_scope.
Theorem Yhdi {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)h ws st item ret:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhH true)s ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yo s h ->sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->Yh2m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->YbX s h ws item ->evaluate(YhH true,s)=(Some(panSem.Return ret),t) ->exists next,Yh2m t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(Yhdg s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)as(X&Reg& (ix&Name&Width&R&Gap) &_&Bounds&Cover&Ic).
destruct Res as(Nst&Size&Live&Loc&Apart&Order&_).
assert(ix=st)by(apply(Ya8 s h h ix st(YaQ s h ix R)(YaQ s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp&_&_&_&H0&Al&Max&_&Tx&FM&MF&FH&_).
assert(hp=h)by(unfold Yo in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:Yetk st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(Yetm initial(YhH true)s h buf X M Base Root
ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))ltac:(lia)ltac:(lia)Align Low st s t ret(reached_root _ _)KB Entry Run)as((top&next&Ptr&Atop&Span&Named&SizeN&Ready&_&Addr&Orig) &Kept).
assert(Origin:forall p k,YZ next p k ->YZ st p k \/
(88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(Yezy s t h top(YZ st)st next H Ptr Ready Addr Orig(fun _ _ S=>S)p k Seg)as[J|(J&Wide&From&To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold Yo in P,Ptr;rewrite Ptr in P;injection P as<-;exact Ready.
- split;[exact Loc|split].
+intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
*exact(Apart p k q l J S).
*destruct Cache as(_&_&_&_&Rd);right;exact(N.le_trans _ _ _(Yeto s h item Rd q l S)Fresh).
+split.
*intros p k[Seg|J];[|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
-- exact(Order p k(or_introl J)).
-- unfold YV;lia.
*destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(Yhde s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X(Y8v msg st item)(Y8v msg next item)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof Qb6D.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yar _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k[Seg|J];[|left;now right].
destruct(Origin p k Seg)as[S|S];[left;now left|now right].
Qed.
End Qc9D.
Module Qc9E.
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
Import Qpp Qboj QbqB QbqC QbqD QboV QboY QboW QeE QT Qag Qb7A QU Qav Qan Qaj Qbnq QlU QQ Qab Qai Q2M QJ QaV Qb8 Qac Qaa QN Qaq Qas QG Qne Qaxu Qaxn Qae QdX QcF.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yi guestFn_idx_start_storage).
Local Opaque Yh guestAst evaluate.
Import Qc8A Qc97 Qc9C Qc9D.
Theorem Yhdj input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->aligned 3 buf ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ynq en tx addr ->Yh2m en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yg9 en ws bs pl msg X item ->Yo en hp ->YbX en hp ws item ->w2n ws+40<=w2n bs ->Yba start ws ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->forall Y q,Yg9 t ws bs pl msg Y q ->exists st',Yh2m t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' q.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx R Data Ptr Cache End Work Run Y q Q.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yae _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
destruct(Yhda en addr buf Me ltac:(pose proof(w2n_lt msg);lia)t rv Key KB Run)as[(Gl&Scratch)|(u&last&Hit&LocalK&Ev&E&Cl)].
- pose proof(Yh3S en t ws bs pl msg X item buf L ltac:(lia)BM Data Scratch)as AtT.
pose proof(Yhak t ws bs pl msg _ _ item q AtT Q)as Eq;subst q.
destruct Scratch as(Dom&Byte&Keep).
exists st;exact(Yh2o en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item
Me R ltac:(lia)K Gl Dom Byte Keep).
- pose proof(YO9 t last ws bs pl msg Y q L(eq_sym E)Q)as LastData.
pose proof(Yn _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yo z h ->scan_words en z bs msg item ->Yg9 z ws bs pl msg X item/\YbX z h ws item).
{ intros p z h Site H Words.
refine(Yh5n en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yal _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Yh2w en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx R Hit)as[(R1&Words)|(before&mid&val&Seen& (R1&Words) &Mark&Exit)];pose proof R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);assert(Floor:forall b len,YZ st b len ->w2n bs<=w2n b/\YV buf 64 b len)by(intros b len J;destruct(Order b len(or_introl J))as(A0&_&_&Away);split;[lia|exact Away]).
+destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(Yh5m start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)BM ltac:(lia)Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
pose proof(Yhak last ws bs pl msg _ _ item q Final LastData)as Eq;subst q.
destruct(Yhdi start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv
M Base Root L PL B O A K F0 H Low Align LocalK R1 CacheU Ev)as(st' &New).
exists st';exact(Yh2o last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item(YQ _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaO _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(Yhdh input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st
D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB R1 Mark ltac:(lia))as(top&next&P&Al' &Grow&Rmid&WC&DM).
pose proof Rmid as(Name' &_&Ready' &_&Gap' &_).
pose proof(Ready' top P)as Live'.
pose proof(Yh2o mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next(YQ _ _ _ _ Mark(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit)
(fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yo u top)by(change(Yo(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(Yh5m start u last top buf rv bs msg st ws pl(YgY before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)BM ltac:(lia)Align LocalK(YO9 mid u ws bs pl msg _ next L Exit DM)(YwO mid u top ws next Exit WC)Name' Size(Qaxn.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
pose proof(Yhak last ws bs pl msg _ _ next q Final LastData)as Equal;subst q.
destruct(Yhdi start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv
M Base Root L PL B O A K F0 Pu ltac:(lia)Align LocalK Ru(YwO mid u top ws next Exit WC)Ev)as(st' &New).
exists st';exact(Yh2o last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next(YQ _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End Qc9E.
Module Qc9F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qpp Qxf Q7K QbP Qar Qep QbF QboG Qyz QBn QjH QaR Qaq Qas Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc8D QOT Qfo QNc QsT Qbp3 QIk QAM.
Import QboV Qb9 Qcj.
 
Lemma Yhdk {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item st:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YkB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yh2m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
(forall p k,YdF msg item p k ->forall q l,Ydp sources q l ->YV q l p k) ->Yh5k s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns(Reg&_) (Name&_&Ready&_&Apart&_&Rt&hp&parts&records&zones&old&fresh&index&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX)Peer.
split.
- intros p k High;split.
+intros q l[S|(h&r&Ptr&N0&Rd&Seg)];[exact(Peer p k High q l S)|].
rewrite Name in N0;injection N0 as Eq.
assert(r=st)by(exact(Ya8 s h h r st(YaQ s h r Rd)
(YaQ s h st(Ready h Ptr))(eq_sym Eq))).
subst r;exact(Apart q l p k Seg(proj1 High)).
+intros h r Ptr N0 Rd q l S.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ix r N0 Rd p k q l(or_intror High)S);[now right|now left].
- split.
+exact(Yej s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+apply(Yhax s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
split;[exact(proj1 Reg)|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;exact(Protect p k(or_intror High)).
Qed.
End Qc9F.
Module Qc9G.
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
Import QaA Qpp QbqE QboM Q7K QHn Qboe Qbof QeE Qar QA8 QT Qb7A QU QbF Qan QboE Qyz Qbnq Qa6 Qai QJ Qb9 QN QG Qvx QyD QsT Qcj QdX QcF.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import Qc9E Qc9F QbqF QboV QOT Qxf Qboj QOl.
Local Abbreviation index_body:= (Yi guestFn_idx_start_storage).
Local Opaque Yh guestAst evaluate.
Theorem Yhdl input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->Yak bs tx ->aligned 3 buf ->Ydn en bs tx buf arr msg(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->
(exists addr,Ya en(strlit "addr")addr/\Ynq en tx addr) ->Yj2 en bs tx buf arr ->YlX en bs bo buf(Ydp sources) ->YkB en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->YmA en msg ->Yg9 en ws bs pl msg X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yh3I en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->Yh5k en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->YkB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)
(YgY en t X) ->forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->YW2 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YgY en t X)sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Body Run Old Post mid Wmid.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(YVg en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X(proj1 LoopU)Workspace ltac:(lia)ArrFloor ltac:(lia)B ltac:(pose proof(w2n_lt arr);lia))as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hp&r&ix&Named&Width& (Ix&_) &H&_&_&_&_&_&_&_&_&_&_&_&_&Ret&_).
pose proof(Yh5q en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item World Data Body)as Geometry.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh37 input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n YG)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(Yh2Z en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia)Prot Peers H Ret Geometry)as Route.
destruct(Yh35 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Route)as(st&Res).
pose proof(Yh3N en ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X item hp LoopU Data World H)as Cache.
pose proof(YwI en ws bs pl msg X(YdF msg item)item Data(fun p k J _=>J))as Exact.
destruct(Yh5p input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YdF msg item)ws item st addr hp rv t
D Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx Res Exact H Cache End Work Run)as(next&Result).
destruct(Yhdj input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
X ws item st addr hp rv t D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Res Data H Cache End Work Run _ next Result)as(st' &New).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_&_&_&_&_&_&_&Owned).
refine(YwI t ws bs pl msg _ _ next Result _).
intros p len _[J|J];[left;exact(Owned p len J)|now right].
- apply(Yhdk t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_&_&_&_&_&_&_&Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_&_&Fresh&_)].
+exact(proj1(proj1 Old p len J)q l(or_introl S)).
+pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_&_&Bound&_).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End Qc9G.
Module Qc9H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdQ QfA Qbd QaQ QJp Qc30 QcQ QsS QY Qaz QZ QaD QEd Qc31 Qaq QgF.
Open Scope N_scope.
 
Definition Yhdm(bs tab log buf a:word 64):Prop:=
(w2n log+YJ<=w2n a/\w2n a+8<=w2n buf) \/a=(bs+n2w 32)%w \/a=(tab+n2w 56)%w.
Definition Yot {F}(s t:state 64 F)bs tab log buf:=forall a,Yhdm bs tab log buf a ->memory t a=memory s a.
Lemma YHo {F}(s t u:state 64 F)bs tab log buf:Yot s t bs tab log buf ->Yot t u bs tab log buf ->Yot s u bs tab log buf.
Proof. intros A B a P;rewrite(B a P);exact(A a P). Qed.
Lemma Yhdn {F}(sys after t:state 64 F)bs tab log buf env bo dir:w2n log+YJ<=w2n env ->w2n env+8<=w2n bo ->w2n bo+88<=w2n dir ->w2n bo+88<=w2n buf ->YePP dir buf sys after ->YfO after bs tab ->Yot after t bs tab log buf ->Yj t bo 24=Yj after bo 24/\memory t env=memory after env/\
YePP dir buf sys t/\YwR t bs.
Proof.
intros L E B D Slab Root Keep.
split;[unfold Yj;apply Keep;left;rewrite Yq by(pose proof(w2n_lt buf);lia);lia|].
split;[apply Keep;left;lia|].
split.
- intros a Lo Hi;rewrite(Keep a);[exact(Slab a Lo Hi)|left;lia].
- exact(YhTU after t bs tab Root(Keep _(or_intror(or_introl eq_refl)))
(Keep _(or_intror(or_intror eq_refl)))).
Qed.
 
Definition YCG(buf:word 64):word 64:=n2w(w2n buf-128).
Lemma Yhdo(buf:word 64):128<=w2n buf ->w2n(YCG buf)+128=w2n buf.
Proof.
intros B;unfold YCG;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia.
Qed.
Lemma Yhdp {F}(s:state 64 F)bs arr buf:w2n(YE bs)<=w2n arr+128 ->w2n arr+128<=w2n buf ->YeZ s bs(YCG buf) ->YeZ s bs arr.
Proof.
intros L H Rows hp items B R q I b n Seg.
pose proof(Rows hp items B R q I b n Seg)as A.
unfold YV,Yc6 in*;rewrite Yhdo in A by lia;lia.
Qed.
End Qc9H.
Module Qc9I.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import Qb83 Qc9H QNT Qa9 QP9 Qb9 QgF Qc0 QaR QN Qaq Qas Qaz QsS Qb64 Qea QaW Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yhdq {F}(s:state 64 F)tx specs fresh:Yb1 s tx ->List.Forall2(YaR s tx)specs fresh ->
(forall spec,List.In spec specs ->List.In spec tx_rows) ->forall q,List.In q fresh ->w2n tx+72<=w2n(Yx q).
Proof.
intros O B;induction B as[|spec r rest rs Bind More IH];intros Sub q I;[contradiction|].
destruct I as[<-|I].
- exact(O spec _(Sub spec(or_introl eq_refl))(proj2(proj1 Bind))).
- apply IH;[intros i J;apply Sub;right;exact J|exact I].
Qed.
Definition band_owns owns bs buf:=YLy owns(YE bs)(YCG buf).
Theorem Yhdr {F}(s:state 64 F)bs tx msg fence first owns buf:YaT s bs tx msg fence first owns ->YrE msg tx s ->88<=w2n(YE bs) ->w2n(YE bs)+64<=w2n buf ->w2n buf<=w2n tx ->YeZ s bs(YCG buf) ->YaT s bs tx msg fence first(band_owns owns bs buf).
Proof.
intros(h&os&fs&ws&Ptr&A&Max&B&T&Fm&M&H&Bs&Ts&O&R&W&Group&ND&Bounds)
((WA&WK) &Tx)Low Fit End Rows.
pose proof(Yhdo buf ltac:(lia))as Eq.
exists h,os,fs,ws;repeat match goal with|- _/\ _=>split;[assumption|]end.
split;[|split;[exact ND|intros b len[I|[-> ->]];[exact(Bounds b len I)|unfold Yc6;lia]]].
apply YejX;[exact Group|].
assert(Warm:YfpI s msg fence)by(intros i[->| ->];lia).
intros q I b len Seg.
pose proof(Yt4 s h q b len(YaQ s h q(proj1(proj1 Group q I)))Seg)as L.
apply in_app_or in I as[J|J].
- apply in_app_or in J as[K|K].
+assert(Go:forall r,List.In r os ->YaB s h r).
{ intros r Ir;assert(Ir0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
exact(proj1(proj1 Group r Ir0)). }
exact(Rows h os O Go q K b len Seg).
+pose proof(Yhdq s tx _ fs Tx R(fun _ i=>i)q K).
unfold YV,Yc6;lia.
- pose proof(YfpK s msg fence ws Warm W q J).
unfold YV,Yc6;lia.
Qed.
End Qc9I.
Module Qc9J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qpy QJ Qc9I Qc31 Qc9H Qb6 QU QaJ QZ FrameIterationWork QbZ QQ Qje Qcr QzT Qac QaR QN Qaz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Definition band_state {F}(head:state 64 F)bs tx msg fence first owns tab log buf(x:state 64 F):=Y7 x bs tx msg fence first(band_owns owns bs buf) /\Yot head x bs tab log buf.
Lemma band_state_frame {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:Yl y=Yl x ->band_state head bs tx msg fence first owns tab log buf x ->band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros E(R&W);split;[exact(Ya4 x y bs tx msg fence first E _ R)|].
intros a A;rewrite(f_equal(@memory _ _)E:memory y=memory x);exact(W a A).
Qed.
Section Step.
Context {F:Type}(head:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(tab log buf:word 64).
Let I:=band_state head bs tx msg fence first owns tab log buf.
Theorem Yhds(x y:state 64 F):mapped x ->Ycl x ->YfO head bs tab ->w2n(YE bs)<=w2n buf ->w2n buf<=w2n tx ->evaluate(YU,dec_clock x)=(None,y) ->I x ->
(forall mid fin,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybu,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin) ->
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
reached YU(dec_clock x)YA a ->eval a Yaq=Some(ValWord(w2w op)) ->~YeK a op ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->I a ->I u) ->I y.
Proof.
intros M Pl Seed Key End Run Ix Finish Dispatch.
destruct(YbMV _ _(dec_clock x)y(proj1 M)(reached_root _ _)Run)as[(mid&fin&Visit&_&Done&Frame&Call&Y)|(pc&u&Visit&Call&Y)].
- assert(E:Yl y=Yl fin)by(now rewrite Y).
exact(band_state_frame head fin y _ _ _ _ _ _ _ _ _ E(Finish mid fin Visit Frame Done Call E(band_state_frame head x mid _ _ _ _ _ _ _ _ _ Frame Ix))).
- set(a:=Ybk(Ya0(dec_clock x))pc)in*.
assert(Ia:I a)by exact(band_state_frame head x a _ _ _ _ _ _ _ _ _ eq_refl Ix).
assert(E:Yl y=Yl u)by(now rewrite Y).
apply(band_state_frame head u y bs tx msg fence first owns tab log buf E).
destruct(YSh a u Call)as(op&Fetch).
destruct(classic(YeK a op))as[Test|Other];[|exact(Dispatch pc u op Visit Fetch Other Call E Ia)].
destruct Pl as(ev&rec&Fr&Low&Gap&St).
destruct Ia as(Rt&W).
split;[exact(proj1(YfMj a u ev rec op bs tx msg fence first _ Test Fetch M Fr Low Gap St Call Rt))|].
destruct Rt as(hp&os&fs&ws&H&_&Max&_&Tx&Fm&Msg&Top&_).
destruct(YFI a u ev rec hp op Test Fetch M Fr Low Gap St H Max Call)as(_&_&Keep).
destruct Seed as(_&_&Bt&Tk).
intros p A;rewrite Keep;[exact(W p A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Step.
End Qc9J.
Module Qc9K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdQ QfA Qbd QaQ QJp Qc30 QcQ QsS QY Qaz QZ QaD QEd Qc31 Qaq QgF Qc9H Qb81 Qr7 Qys.
Open Scope N_scope.
Lemma YyJ {F}(s t:state 64 F)bs tab log buf:YfO s bs tab ->Yot s t bs tab log buf ->YfO t bs tab.
Proof.
intros(Slot&Root&H)Keep;split;[|split;[|exact H]].
- unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact Slot.
- unfold Yd7,Yj;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Root.
Qed.
Lemma Yhdt {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling:YFd s bs pl rows n bo arr tx log buf cell dir floor ceiling ->floor<=w2n dir.
Proof.
intros(h&parts&records&zones&old&fresh&ix&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (Lo&_) &_);exact Lo.
Qed.
Theorem Yhdu {F}(sys after t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns env tab:system_builder_geometry sys bs tx arr buf floor ->w2n bo+88<=w2n arr ->w2n log+YJ<=w2n env ->w2n env+8<=w2n bo ->YfO sys bs tab ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t ->Yot sys after bs tab log buf ->Yot after t bs tab log buf ->YeZ t bs(YCG buf) ->Yj t bo 24=Yj after bo 24/\memory t env=memory after env/\
YePP dir buf sys t/\YeZ t bs arr/\YwR t bs.
Proof.
intros Geo BA Low Room Seed(_&Cat&_)Init Keep Rows.
pose proof(Yhdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cat)as D.
destruct Geo as[_ _ Key Buf _ _ Floor].
assert(Slab:YePP dir buf sys after)by(intros a A B;apply Init;left;lia).
destruct(Yhdn sys after t bs tab log buf env bo dir Low Room ltac:(lia)ltac:(lia)Slab(YyJ _ _ _ _ _ _ Seed Init)Keep)as(O&E&S&R).
exact(conj O(conj E(conj S(conj(Yhdp t bs arr buf ltac:(lia)Buf Rows)R)))).
Qed.
End Qc9K.
Module Qc9L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QbMZ Qb8d Qbd QSn QcK QY QT QU QQ Qw5 Qa9 Qb9 Qn0 QaI QaR Qaq Qas Qf6 QaQ Qae Qbq QaW Qcp Qad QbMb QbMa.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qc31 QZ Qaz.
Lemma Yhdv {F}(s:state 64 F)bs tx dst old fresh tab:List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YfxP s bs tx dst ->YfO s bs tab ->exists front item post,old++fresh=front++item::post/\Yx item=dst/\
exists q,List.In q front/\Yx q=tab.
Proof.
intros Block Tx Mark(Slot&_).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre&tail&Pre&Last&Eold).
destruct(Ybn s bs block_rows pre(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq& ((_&Q) &_)).
change(Yj s bs 32=Word(Yx q))in Q.
assert(Addr:Yx q=tab)by congruence.
assert(InQ:List.In q pre)by(rewrite Eq;apply in_elt).
destruct Mark as[D|(spec&Tin&Mut&D)].
- inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
pose proof(proj2(proj1 Br))as Hit.
change(Yj s bs 72=Word(Yx r))in Hit.
exists(l++q::u),r,fresh;split;[rewrite<-app_assoc;reflexivity|split;[congruence|exists q;auto]].
- destruct(Ybn s tx _ _ spec Tx Tin)as(prefix&item&rest&E& ((_&W) &_)).
exists(old++prefix),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|]].
exists q;split;[apply in_or_app;left;rewrite Eold;apply in_or_app;now left|exact Addr].
Qed.
Theorem Yhdw {F}(s t:state 64 F)bs tx msg fence first dst key value ret tab(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->YfxP s bs tx dst ->YfxK s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YfO s bs tab ->
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
Yj t tab 56=Yj s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Supported ArgD Key Val Run Seed.
destruct(Yhdv s bs tx dst old fresh tab Block Tx Slot Seed)as(front&target&post&Rows&Di&q0&Iq&Aq).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence)Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->Yx target<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx front)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YA2 s hp owns _(target::front++tail)
(fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(YfxN s t hp owns target(front++tail)key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Members&Keep).
split;[intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)|].
unfold Yj;apply(Keep tab 88).
- right;exists q0;split;[apply in_or_app;now left|left;auto].
- destruct Seed as(_&_&_&End).
unfold YB;rewrite Yq by(pose proof(w2n_lt(YE bs));lia);lia.
Qed.
End Qc9L.
Module Qc9M.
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
Import lemmas.
Import alignment.
Import asm.
Import Qeb QaA Qwc Qb8d QbMd QbMa QbMc Qqz Qar QY QT QU QbF QZ Qcm QaH QQ QmA Qn5 Qbs Qac QN Qaq Qas QyD QaQ QfJ Qae Qea QaW Qcp QbMb QnK Qs4.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qc9L QbMe Qc31 QcQ QaR Qbac.
Lemma Yhdx {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop)outer:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->YfxP s bs tx dst ->mark_key s dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfO s bs outer ->YfO t bs outer.
Proof.
intros B T F0 M R Slot Target D K V Run Seed.
destruct(Yhdw s t bs tx msg fence first dst key value ret outer owns B T F0 M R Slot(YfxL s owns dst key Target)D K V Run Seed)as(W&E).
destruct Seed as(Name&Root&Low&High).
split;[unfold Yj;rewrite(W bs 80 _ B);[exact Name|unfold YB;rewrite Yq by(pose proof(w2n_lt outer);lia);lia]|].
unfold Yd7 in*;rewrite E;auto.
Qed.
Lemma Yhdy {F}phase(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)outer name key:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YfO s bs outer ->mapped s ->account_key_phase phase s tx key ->Ya s(strlit name)key ->evaluate(YdZ 8 name,s)=(None,t) ->YfO t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
destruct(YfxV phase s tx key hp H A Ready)as(tab&Slot&Target).
destruct(Ylk s t 8 name tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 8=Word tab)by(change(Yj(Yl en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(Yib s en h r Entry Row)Q)). }
change(YfO(Yl t)bs outer);rewrite Exit.
exact(Yhdx en fin bs tx msg fence first tab key(n2w 1)ret owns outer
B Tx F0 Me(YWa s en _ _ _ _ _ _ Entry Before)
(or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body
ltac:(change(YfO(Yl en)bs outer);rewrite Entry;exact Seed)).
Qed.
Lemma Yhdz {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)outer key result:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YfO s bs outer ->mapped s ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->YfO t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp&os&fs&ws&H&A&_&_&_&_&_&_&Bs&_).
destruct(YfxX s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoV s t bs tab result(proj1 M)Bs Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(Yib s en h r Entry Row)Q)). }
change(YfO(Yl t)bs outer);rewrite Exit.
exact(Yhdx en fin bs tx msg fence first tab key(n2w 1)ret owns outer
B Tx F0 Me(YWa s en _ _ _ _ _ _ Entry Before)
(or_introl SlotE)TargetE T Key V Body
ltac:(change(YfO(Yl en)bs outer);rewrite Entry;exact Seed)).
Qed.
End Qc9M.
Module Qc9N.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import Qjh Qeb QaA QaB Qc9M Qc9I Qc31 Qc9H Qfo Qcy Qar QY QT Q2P QU QcQ Qan QZ Qaj QU2 QgT QOL QQ QbS Qaj8 Qs4 Qn5 QML Qxn Q5I QSw QWq Qab Qai QiQ QJ Qgl Qac QgF Qaa Qbh QaI QaR QNe QN Qaq QG Qaz Qae Qbo QxJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yhe0 {F} bs outer(s t:state 64 F):Yl t=Yl s ->YfO s bs outer ->YfO t bs outer.
Proof. intros E Z;change(YfO(Yl t)bs outer);rewrite E;exact Z. Qed.
Lemma Yhe1 {F}(s t:state 64 F)bs outer tx msg fence first hp owns:Y7 s bs tx msg fence first owns ->Yo s hp ->w2n(YE bs)+64<=w2n tx ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YfO s bs outer ->YfO t bs outer.
Proof.
intros(h&os&fs&ws&H&_&_&L&T&F1&F2&F3&_)P Key Words(Handle&Root&B&E).
unfold Yo in H,P;rewrite P in H;injection H as<-.
unfold YfO,Yd7,Yj in*;pose proof(w2n_lt hp).
rewrite !Words by(rewrite Yq by lia;lia);auto.
Qed.
Theorem Yhe2 {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->YfO s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YeW s bs key ->Ya s(strlit "addr")key ->YGF root start(fun u=>RM u/\RO u/\YfO u bs outer) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\YfO t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Ypq _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycm s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(Yhg s t _ _ _ _ _ _ Frame TablesO)(Yhe0 bs outer s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycm s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(Yhg s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(Yhe0 bs outer s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(Yio s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(Y7B mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf5t mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(YdcR mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(Yf5u mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(Yhdz mark marked bs tx msg fence first owns outer key value TmO BsR TxR MsgR Fm Mm(Yio s mark bs key Entry Phase)Key Write)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycm marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(Yhg marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(Yhe0 bs outer marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycm done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(Yhg done_ t _ _ _ _ _ _ Exit WdO)(Yhe0 bs outer done_ t Exit WdF))).
Qed.
Local Definition optional_tail_t:=YmT(Yi guestFn_get_account_optional).
Theorem Yhe3 {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start(Yi guestFn_get_account_optional)s ->RM s ->RO s ->YfO s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->YGF root start(fun u=>RM u/\RO u/\YfO u bs outer) ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\YfO t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf5k true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(Yhdy true s u bs tx msg fence first owns outer "addr" key TablesO BsR TxR MsgR Fz Ms Phase Addr Mark)as Fu.
pose proof(YZS s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycm u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(Yhg u t _ _ _ _ _ _ Same RuO)(Yhe0 bs outer u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycm u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(Yhg u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(Yhe0 bs outer u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf5k false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(Yhdy false mark marked bs tx msg fence first owns outer "addr" key RmO BsR TxR MsgR Fm Mm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))AddrM MarkM)as Fmk.
pose proof(YZS mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yio u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yhe2 root start marked last outer key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ(YDM mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycm last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(Yhg last t _ _ _ _ _ _ Exit Lo)(Yhe0 bs outer last t Exit Lf))).
Qed.
Lemma Yhe4 input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)outer:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->w2n(YE bs)+64<=w2n tx ->YGF(Yi guestFn_get_account)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\YfO u bs outer).
Proof.
intros D start Root U P Run Low Sponge P88 KeyGap en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf60 input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(Yhe1 en last bs outer tx msg fence first hp owns Ro H KeyGap Keep Fz).
Qed.
Theorem Yhe5 input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first outer(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
reached QG.entry_call start root scope ->reached root scope(Yi guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->YfO s bs outer ->w2n(YE bs)+64<=w2n tx ->YGF root scope(fun u=>RM u/\RO u/\YfO u bs outer) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\YfO t bs outer.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Seed KeyGap Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YMa input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\YfO u bs outer)D Root Visit(conj Tables(conj TablesO Seed))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycm u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(Yhg u v bs tx msg fence first owns E B)(Yhe0 bs outer u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(Ytw u v bs tx msg fence first owns hp next B Fr)|]].
exact(Yhe1 u v bs outer tx msg fence first hp owns B(table_heap_before _ _ _ _ Fr)KeyGap(fun a _ H=>table_older_words _ _ _ _ Fr a H)C).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yio s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yhe3 root scope en last outer key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem Yhe6 input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yao en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->YeW en bs key ->Ya en(strlit "addr")key ->Y7 en bs tx msg fence first(band_owns region bs buf) ->YfO en bs outer ->w2n(YE bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->Y7 z bs tx msg fence first(band_owns region bs buf) /\
Yot en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in*.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YqH en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yi guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
split;[exact(Yej z bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yc6(YE bs)(YCG buf)).
split;[left;right;auto|unfold YB,Yc6;rewrite Yhdo by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YB;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- destruct(Yhe5 input ctxt initial k(Yi guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first outer O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka Seed ltac:(lia)
(Yhe4 input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer D At U P Run Low Sponge P88 ltac:(lia))Run)as(_&_&_&Final&_).
exact(eq_trans Final(eq_sym Root)).
Qed.
End Qc9N.
Module Qc9O.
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
Import Qeb QbMa QbMb QbMc Qbbb Qcy Qar QY QT QU QnK QaH QQ QJ Qac QnS QaI QaR QN Qaq Qas QK9 QaQ Qae Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qjh Qeb QaA QaB Qc9I Qc31 Qc9H Qfo Qcy Qar QY QT Q2P QU QcQ Qan QZ Qaj QU2 QgT QOL QQ QbS Qaj8 Qs4 Qn5 QML Qxn Q5I QSw QWq Qab Qai QiQ QJ Qgl Qac QgF Qaa Qbh QaI QaR QNe QN Qaq QG Qaz Qae Qbo QxJ.
Import Qc9N Qc9M QnS.
Section Owner.
Variable outer:word 64.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>Y7 x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:S.
Local Abbreviation P:=(fun x:S=>YfO x bs outer/\frozen O bs origin x).
Lemma Yhe7(s t en fin:S)base off key ret:mapped s ->Yl en=Yl s ->Yl t=Yl fin ->Ye6 s base off 20 key ->
(forall tab,Yan s base off tab ->YfxP en bs tx tab/\Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->Own s/\P s ->Own t/\P t.
Proof.
intros M Entry Exit(hp&r&H&Slot&R&W&Q)Pick Key V Body(Tables&Seed&I).
destruct(Pick _ Slot)as(A&T).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Target:mark_key en(Yx r)key).
{ exists hp,r;split;[change(Yo(Yl en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(Yib s en hp r Entry R)(or_intror Q))). }
destruct(YfxR en fin bs tx msg fence first _ key(n2w 1)ret O BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables)A(YfxL en O _ key Target)T Key V Body)as(Final&Protected&_).
split;[exact(YuU fin t bs tx msg fence first O Exit Final)|].
split.
- apply(Yhe0 bs outer fin t Exit).
exact(Yhdx en fin bs tx msg fence first _ key(n2w 1)ret O outer BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables)A Target T Key V Body(Yhe0 bs outer s en Entry Seed)).
- refine(frozen_owned O bs origin s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
Theorem Yhe8 root(start s t:S)key ret:mapped start ->reached root start(Yi guestFn_get_account_optional)s ->RM s ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x/\P x ->RM y/\Own y/\P y) ->Own s/\P s ->RM t/\Own t/\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(Y8w bs pl rows n bo arr tx log builder msg fence first root start Map(fun x=>Own x/\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0&I0);split;[exact(YuU x y bs tx msg fence first O E O0)|].
exact(conj(Yhe0 bs outer x y E(proj1 I0))(frozen_frame O bs origin x y E(proj2 I0))).
- intros x y addr(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Ylk x y 8 "addr" tx(Yx row)addr(proj1 M)Ts Slot A Mark)as(en&fin&rv&T&Arg&V&Entry&Body&Exit).
refine(Yhe7 x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yj(Yl en)tx 8=Word(Yx row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(YoV x y bs(Yx row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(Yhe7 x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yx row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem Yhe9 input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yao en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,Ye6 en tx 8 20 key ->Ye6 en bs 72 20 key ->Ya en(strlit "addr")key ->Y7 en bs tx msg fence first(band_owns region bs buf) ->YfO en bs outer ->w2n(YE bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->Y7 z bs tx msg fence first(band_owns region bs buf) /\
Yot en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in*.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YqH en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
assert(G:w2n(YE bs)+64<=w2n tx)by lia.
set(R:=fun x=>Yao x bs pl rows n bo arr tx log builder msg fence first/\
Y7 x bs tx msg fence first O/\YfO x bs outer/\frozen O bs en x).
assert(Post:R z).
{ refine(YMa input ctxt initial k(Yi guestFn_get_account)en en z ret R
D At(reached_root _ _) (conj RM(conj RO(conj Seed(fun a _=>eq_refl))))_ _ _ _ Run).
- intros u v E(A&X&C&Y);exact(conj(Ycm u v bs pl rows n bo arr tx log builder msg fence first E A)
(conj(Yhg u v bs tx msg fence first O E X)(conj(Yhe0 bs outer u v E C)(frozen_frame O bs en u v E Y)))).
- intros u((hp&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A&X&C&Y)Fr;split;[exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(Ytw u v bs tx msg fence first O hp next X Fr)|split]].
+exact(Yhe1 u v bs outer tx msg fence first hp O X(table_heap_before _ _ _ _ Fr)G(fun a _ H=>table_older_words _ _ _ _ Fr a H)C).
+intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a X(table_heap_before _ _ _ _ Fr)T));exact(Y a T).
- intros u v rv Site Eq Ad(A&Rest)Opt.
refine(Yhe8 outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR en
_ en u v key rv(path_mapped _ _ _ _ M At)Site A(YnK en u tx 8 20 key Eq Kp)
(YnK en u bs 72 20 key Eq Kb) (Ad key Ka)Opt _ Rest).
intros x y val W Rx Read(X&C&Y).
destruct(Yhe4 input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer
D At U P Run Low Sponge P88 G x y val W(conj Rx(conj X C))Read)as(Ay&Xy&Cy).
exact(conj Ay(conj Xy(conj Cy(proj2(proj2(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en
D At U P Run Low Sponge P88 x y val W(conj Rx(conj X Y))Read)))))). }
destruct Post as(_&ROz& (_&Final&_) &Fz).
split;[exact(Yej z bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yc6(YE bs)(YCG buf)).
split;[left;right;auto|unfold YB,Yc6;rewrite Yhdo by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YB;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End Qc9O.
Module Qc9P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qjh Q1y QbEt QkL QbW4 QbMX QGo Q0x Qjp Qhe QbVB QHV QbgP Qee QbjO QbjP Qbfg QbgQ QDN QY QT Qkd Qan Qr8 QZ Qaj QnW QaD QgB QaU Qqv QdE QdV QQ Qvv Qa6 QbO Qfq Qab Qai QJ QaV Qb8 Qaa QN QkC QG QEL Qea.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import Qc9J Qc9K Qc9O Qc9N Qc31 Qc9H QbMY Qac Qm3 QoF Qaz.
Lemma Y4X {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YiF ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros(_&_&Bt&Tk)Gap EndBuf Dom Byte Keys Words(R&W).
split;[exact(Yi0 x y bs tx msg fence first _ R Dom Byte Keys Words)|].
pose proof R as(h&_&_&_&_&_&Hi&_&Tx&Fm&M&Top&_).
change(w2n h<=scratchStart)in Hi.
intros a A;rewrite Words;[exact(W a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem YheA input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let body:=Yi guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ycv bs tx msg fence first h target ->Yb1 h tx ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->let P:=fun s=>band_state head bs tx msg fence first region tab log buf s/\
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\
YeT h s bs tx msg fence first/\rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
exists a b,Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Seed KeyGap LogBuf EndBuf P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&_&_&J0&Ix0&_).
refine(YgnD body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc&Rows&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf F Cc)|].
split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(YuG h x y _ _ _ _ _ F Rec)|].
exact(conj(Yjq x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjZ x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(Yik x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Cc&Rows&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(Ytj stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Y4X head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words Cc)|].
split;[exact(YfgJ stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(YgNp stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(Ytp x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqR stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(Ysr stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Cc&Rows&Rec&J&Ix&a&b&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeX en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
destruct TK as[Sep|TK].
{ assert(Mode:Yd6 en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
destruct(Yhe6 input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1 L)Floor target Kp Kb Key(proj1 Cc)
(YyJ head en bs tab log buf Seed(proj2 Cc))KeyGap LogBuf EndBuf)as(New&Frame).
split;[exact(conj New(YHo head en z bs tab log buf(proj2 Cc)Frame))|].
split;[exact(YgLt input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor Before After target Kp Kb Key Rows)|].
destruct(Y6T input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split;[exact(Yqf h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(Yfb2 input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I&Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:Yb1 en tx).
{ apply(YhK h en tx Fields).
intros spec I;pose proof(YCz spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ytj YtF h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YR6 h en bs tx msg fence first target Rec TK)as KeyE.
destruct(Ylf en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Ygkf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(YgnC en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
destruct(Yhe9 input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1 L)Floor target Kp Kb Key(proj1 Cc)
(YyJ head en bs tab log buf Seed(proj2 Cc))KeyGap LogBuf EndBuf)as(New&Frame).
split;[exact(conj New(YHo head en z bs tab log buf(proj2 Cc)Frame))|].
split;[exact(Ygsn input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v
D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(Yqf h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qc9P.
Module Qc9Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QkL QbW4 QGo QbVb Qjp QbjQ Qee QbMY QDN QY QT Qan Qr8 QaJ Qaj QaD QaU Qqv QdE QQ Qa6 QbO Qfq Qab Qai Qce QJ Qb8 Qac Qaa QN QG Qea.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Import Qc9P Qc9J Qc31 Qaz.
Theorem YheB input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let body:=Yi guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ycv bs tx msg fence first s target ->Yb1 s tx ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys(Yi guestFn_op_selfbalance)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_selfbalance,h)=(r,y) ->Yaf r ->Ya5 y ev rec/\band_state head bs tx msg fence first region tab log buf y/\
Ybw y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(RegH:YeT s h bs tx msg fence first).
{ refine(YuG s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb1 h tx).
{ apply(YhK s h tx Fields);intros;unfold Yj;now rewrite Mem. }
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Prefix)as Cache.
assert(Id:YeT h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(YheA input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf
D Sys Site U V Time Floor Order Before After N Lim Ch Th(Ylu bs tx msg fence first s h target RegH TK)FieldsH Seed KeyGap LogBuf EndBuf(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))))Run Good)as(Cy&By&_&Jy&_).
exact(conj(proj1(proj1(proj1 Jy)))(conj Cy By)). }
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&Byte&Keys&_)]Words Old.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Old).
- exact(Y4X head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom Byte Keys Words Old). }
refine(proj1(proj2(Y8e Q Keep main sys s t ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl)At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r S E R G;destruct(Both h y r S E R G)as(A&C0&B);exact(conj B(conj C0 A)).
Qed.
End Qc9Q.
Module Qc9R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEx QbDa Q3W Qc9J Qc31 QU QaJ QZ FrameIterationWork QbZ Qmp QQ Qcr QJ Qac QoF Qaa QN QG Qaz Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import SourceSemantics.
Definition YheC(op:word 64):Prop:=YfJa op=true \/YfbB op=true.
Theorem YheD input ctxt s0 k(head a out:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop)tab log buf op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->Ycl a ->YfO head bs tab ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->YheC op ->eval a Yaq=Some(ValWord op) ->evaluate(YA,a)=(None,out) ->band_state head bs tx msg fence first owns tab log buf a ->band_state head bs tx msg fence first owns tab log buf out.
Proof.
intros D start Site(ev&rec&Fr&Low&Gap&St) (_&_&Bt&Tk)Key Before End Pfx Check Fetch Call(Rt&Old).
destruct(Y5H input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof Rt as(hp&_&_&_&H&_&Hi&_&Tx&Fm&M&Top&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n hp<=scratchStart)in Hi.
assert(Frame:(forall j,List.In j YiF ->FLOOKUP(globals out)j=FLOOKUP(globals a)j) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory out p=memory a p).
{ destruct Check as[C|C].
- exact(proj2(YfUF input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)).
- exact(proj2(YfbH input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)). }
destruct Frame as(Keys&Keep).
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(YfbJ a out bs tx msg fence first _ _(w2n ws+640)Rt Rt(or_introl Pfx)Fit);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros h Hp x X Y;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Keep x X ltac:(lia)).
- intros p A;rewrite<-(Old p A);apply Keep;destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Definition YheE {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybu,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin) /\
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
reached YU(dec_clock x)YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~YheC(w2w op) ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->I a ->I u).
Theorem YheF input ctxt s0 k(head x y:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop)tab log buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YU(dec_clock x) ->mapped x ->Ycl x ->YfO head bs tab ->w2n(YE bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->evaluate(YU,dec_clock x)=(None,y) ->band_state head bs tx msg fence first owns tab log buf x ->YheE head x y bs tx msg fence first owns tab log buf ->band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros D start At M Pl Seed Key Before End Pfx Run Ix(Finish&Dispatch).
apply(Yhds head bs tx msg fence first owns tab log buf x y M Pl Seed ltac:(lia)End Run Ix Finish).
intros pc u op a Site Fetch NotPlaced Call E Ia.
destruct(classic(YheC(w2w op)))as[Check|Other].
- assert(Pa:Ycl a).
{ destruct Pl as(ev&rec&Fr&Lo&Gap&St);exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
exact(YheD input ctxt s0 k head a u bs tx msg fence first owns tab log buf(w2w op)D(Yn _ _ _ _ _ _ At Site)Pa Seed Key Before End Pfx Check Fetch Call Ia).
- exact(Dispatch pc u op Site Fetch NotPlaced Other Call E Ia).
Qed.
End Qc9R.
Module Qc9S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTY QbUw Qc9R Qc9J QbUv QbmE QbT3 Qc7S QiM Qc31 QfL QB0 QiE QbV2 Qbd QcK QY QT QU Qan QaJ QZ FrameIterationWork QbZ QQ QaK Qa6 Qai Qcr QJ Qac QoF Qaa QN QhQ QG Qaz QaQ Qae QbDb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import SourceSemantics.
 
Lemma YheG {F}(head s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)tab log buf:YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall hp a,Yo s hp ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgLT bs log a ->YOY bs a ->memory t a=memory s a) ->band_state head bs tx msg fence first owns tab log buf s ->band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros(_&_&Bt&Tk)Gap Hi End Pfx K Keys Dom Byte W(Rt&Old).
pose proof Rt as(h&_&_&_&Ptr&_&_&_&Tx&Fm&M&Top&_).
pose proof(w2n_lt h)as Cap.
split.
- apply(YfUY s t bs tx msg fence first _ _ Rt Rt(or_introl Pfx) (or_introl K)ltac:(unfold Yak;split;lia));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte| |].
+intros row In;unfold Yj;apply(W h _ Ptr).
all:assert(Off:record_offset row+8<=56 \/record_offset row=72)by(apply in_app_or in In as[Orig|[<-|[]]];[left;pose proof(YiG 56 block_rows eq_refl row Orig);lia|right;reflexivity]).
all:unfold YgLT,YOY;rewrite Yq by lia;lia.
+intros hp H a L A Safe;apply(W hp _ H);[lia|exact A|intros _ _;exact Safe|right;lia].
- intros a P;rewrite<-(Old a P);apply(W h _ Ptr).
all:unfold YgLT,YOY;destruct P as[Inside|[-> | -> ]];try rewrite Yq by lia;lia.
Qed.
Definition YheH {F}(s:state 64 F)(op:word 8):Prop:=w2n op=64 \/ (Ykn op \/w2n op=92) \/Ymy s(w2n op).
Theorem YheI input ctxt s0 k sys head s t lower(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YhA start pl ->YLV start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n bs ->Ycl s ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->YheH s op ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->band_state head bs tx msg fence first owns tab log buf s ->band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K Kind Fetch Run I.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 I)as(h&os&fs&ws&Ptr&_&Max&Bt&Tx&Gap&Mt&Top&Bs&_).
change(w2n h<=scratchStart)in Max.
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
destruct Kind as[Hash|[Ar|MemOp]].
- unfold w2w in Fetch;rewrite Hash in Fetch.
destruct Pl as(ev&rec&Fr&Low&Ge&St).
destruct(YgLV start s t ev rec _ bs M(Yn _ _ _ _ _ _ Root Site)ancestor_byte_checked Fetch Fr Low Ge St Bs ltac:(lia)Run)as(_&Keys&Mem).
refine(YheG head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H _ Bound _ Away;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;auto;lia.
- destruct(YgLh input ctxt s0 k sys s t op bs pl tx msg fence first _ log
D M Root Site Ar Fetch Run Digits KeyFloor PL Key(proj1 I)Pl)as(_&Keys&_&_&Mem).
refine(YheG head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound Safe _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;auto;lia.
- destruct(YhZm input ctxt s0 k sys head s t lower(w2n op)h bs pl rows n bo arr tx log buf address msg fence first lo
D M U P Root Path At Time Fund Ptr Max Pl MemOp Fetch Run)as(_&Keys&_&_&Mem).
refine(YheG head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound _ _;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;lia.
Qed.
Definition YheJ {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybu,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin) /\
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
reached YU(dec_clock x)YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~YheC(w2w op) ->List.In(w2n op)Yfr ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->I a ->I u).
Theorem YheK input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YU(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->YhA start pl ->YLV start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n bs ->Ycl x ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->YheJ head x y bs tx msg fence first owns tab log buf ->YheE head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K(Fin&Disp).
split;[exact Fin|].
intros pc u op a Site Fetch Unpriced NotArith Call E Ia.
assert(Fa:Yu5 start head a lower bs pl rows n bo arr tx log buf address msg fence first lo)by exact Fund.
destruct(classic(YheH a op))as[Kind|Other].
- assert(Pa:Ycl a).
{ destruct Pl as(ev&rec&Fr&Low&Gap&St);exists ev,rec;exact(conj Fr(conj Low(conj Gap St))). }
exact(YheI input ctxt s0 k sys head a u lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab
D M U P Root Path(Yn _ _ _ _ _ _ At Site)Time Fa Digits KeyFloor PL Sp Pa Seed Key Hi End Pfx K Kind Fetch Call Ia).
- unfold YheH in Other.
assert(Case:YHL(w2n op))by exact(YgD1 a op ltac:(tauto)ltac:(tauto)ltac:(tauto)Unpriced).
destruct(YgFp a(w2n op)ltac:(tauto)Case)as[W|(_&Bad)].
+exact(Disp pc u op Site Fetch Unpriced NotArith W Call E Ia).
+destruct(Ygyh start head a lower bs pl rows n bo arr tx log buf address msg fence first lo Fa)as(_&_&Safe).
contradiction(Safe _ Bad).
Qed.
End Qc9S.
Module Qc9T.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QkL QbMn QXe Qar QY QT Q2P QU QLX Qsq Qr8 QZ QaD QgU QkZ QQ QgH Qab Qbs QJ Qac Qb9 Qb2y Qb89 QbL4 Qi5 QiN QajH Qm3 QaR QN Qaq Qas QG Qaz QaQ Qae QeQ Qcp Qad QbW4 Qbac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb4L QNT QaI QIf.
 
Lemma YheL {F}(s t:state 64 F)hp tab key rv r(base limit:word 64):mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n tab ->Yx r=tab ->YaP s hp r ->YXZ hp r key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
(evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/
(exists value,Ya s(strlit "value")value/\evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Al Hi Low Bt Bound Order A R Key T K Run.
set(X:=fun b len=>b=base/\len=w2n limit-w2n base).
assert(G:Yc1 s hp X[r]).
{ split.
- intros q[<-|[]];split;[exact(proj1 R)|].
intros b len c n[-> ->]Seg;pose proof(Yt4 s hp r c n(proj1 R)Seg)as Le;rewrite A in Le.
unfold YV;lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(ND:List.NoDup(map Yx[r]))by(constructor;[simpl;tauto|constructor]).
destruct(Yetb s t hp X[r]tab key rv r M H Al Hi G ND ltac:(intros b n[-> ->];lia)
(or_introl A)A R Key T K Run)as(_&_&_&_&_&_&_&Keep&_).
intros a L U;apply(Keep base(w2n limit-w2n base)a(conj eq_refl eq_refl));unfold YB;lia.
Qed.
Theorem YheM {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yi guestFn_jset)s/\
evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yi guestFn_jdel)s/\
evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->88<=w2n bs ->w2n tx<=w2n tab ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->
~(w2n log<=w2n x<w2n log+YJ) ->memory t x=memory s x.
Proof.
intros Ms Facts Before After Slot T K Cases Low Floor x X Lo Away.
destruct Facts as(prior& (rn&N&_&D&_&R&O&_) &_).
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YJ)by(left;left;unfold Ybq;right;right;right;left;right;split;reflexivity).
assert(Buf:owns(YE bs)64)by(left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDE QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgXO s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(Yfxo en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(Yf2o en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x ltac:(left;lia)Away)).
exact(YheL en fin next tab _ rv r bs tx(path_mapped _ _ _ _ Ms AtE)Hen Aln(proj2 Span)Low ltac:(lia)ltac:(lia)Floor A Tr Reg Te Ke(or_intror(ex_intro _ value(conj Ve Ev)))x X Lo).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(Yfse QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
now rewrite Mem.
+destruct(YgXO s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(Yfxo en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(Yf2o en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x ltac:(left;lia)Away)).
exact(YheL en fin next tab _ rv r bs tx(path_mapped _ _ _ _ Ms AtE)Hen Aln(proj2 Span)Low ltac:(lia)ltac:(lia)Floor A Tr Reg Te Ke(or_introl Ev)x X Lo).
Qed.
End Qc9T.
Module Qc9U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QkL QbW4 QDN Qbac QbMy Qar QU QIS Qvl Qr8 Qh2 QaD QQ QiF Qaf Qao QbLA QJ QN QG Qaz Qay Qamr Qc7F.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Import QY Qc9T.
Theorem YheN {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=YfyA::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya u(strlit "k")(YE bs) ->Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->88<=w2n bs ->(forall tab,Yj u tx 64=Word tab ->w2n tx<=w2n tab) ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->~(w2n log<=w2n x<w2n log+YJ) ->memory t x=memory u x.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXY u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy9 u f YfyA rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
intros Low Floor x X Lo Away.
refine(YheM start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _ Low(Floor tab Slot)x X Lo Away).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiF.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXa)as ->.
destruct(Yfsk false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXb)as ->.
right;exact(conj Visit Body).
Qed.
End Qc9U.
Module Qc9V.
Import Qb8p QbMk QbMz Qb81 Qar QbF Qbs QaA Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbI Qbe QaB QDN QbN0 QbHo QbEj QbMy Qd0 QY QT QU QtW QdI Qsq Qr8 QZ QmI QzJ Qh2 QaD QQ Qa6 Qaw Qab QFp QiF QJ Qac Qaa QN SiteTracker QG Qaz Qbv QFs Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Import Qc9U.
Theorem YheO {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start YAj e ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
(forall tab,Yj e tx 64=Word tab ->w2n tx<=w2n tab) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAj,e)=(Some(panSem.Return ret),t) ->88<=w2n bs ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->
~(w2n log<=w2n x<w2n log+YJ) ->
(w2n x+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n x) ->memory t x=memory e x.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk Floor So Rows Run BsLow x X Lo Away GapX.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YE2 in Hi;lia).
cbn[YAj Yi guestFn_set_transient_storage body]in Run.
destruct(YwB YAj e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh2.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXe)as ->.
destruct(Yjw(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YED(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(YwB _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbV 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDw e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yq by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yj x2 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply Floor;unfold Yj in*;rewrite W in S by(right;lia);exact S. }
change(memory t2 x=memory e x).
destruct(YfiX _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(eq_trans _(W x GapX)).
exact(YheN start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey BsLow F2 x X Lo Away).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(YwB _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8S _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnN in D.
injection D as<-;injection E as<-;apply YeN7;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YwG x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
change(memory t4 x=memory e x).
assert(F5:forall tab,Yj x5 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply F2;unfold Yj in*;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(eq_trans _(eq_trans(Keep x ltac:(lia))(W x GapX))).
exact(YheN start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest BsLow F5 x X Lo Away).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qc9V.
Module Qc9W.
Import QaA QbF Qcm Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QiX Qei Qbe QbN4 Qwd QOZ QDN QbHn QbN1 QbHq QbHp QbBg QY QT Qa2 QAS Qr8 QZ QbD Qap QFy QaF Qh2 QaD QaU Qor QQ Qa6 QB2 Qfb Qab QdT QiF Qce QJ Qah QhC Qb53 Qaa QN QvT SiteTracker QG QEL Qaz Qbv Qae Qad.
Import QbN2 Qb8p Qb81 QbP QoF Qbs.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbNW Qc9V Qc9H Qc31 Qar.
Theorem YheP {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ev rec kb r outer:let builder:=BuilderKeyBuffer buf0 in
let Guard:=fun a=>Yfzs bs pl rows n bo arr tx log builder fence first kb a \/Yhdm bs outer log buf0 a in
let Q:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yi guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n tx<=w2n tab) ->YfO h bs outer ->w2n buf0<=w2n tx ->Ya5 h ev rec ->Q h ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->Q t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t/\(forall a,Guard a ->memory t a=memory h a) /\Ya5 t ev rec.
Proof.
intros builder Guard Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor(_&_&Bt&Tk)EndBuf Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_&
(hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
assert(Adr:YB tx 72(tx+n2w 64)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Guard a ->w2n a+8<=scratchStart)by(intros a G;change(w2n hp<=scratchStart)in Max;destruct G as[(_&_&_&b&len&Rg&Cell)|W];
[pose proof(Bnd b len Rg);unfold YB in Cell;lia|destruct W as[H|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia]).
set(P:=fun x=>Q x/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Guard a ->memory x a=memory h a) /\Ya5 x ev rec).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(YfyF h x y bs pl rows n bo arr tx log builder msg fence first PairX(YfyE x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(Yh7 x y ev rec E Current)]. }
refine(Yyr x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y06(Yi guestFn_op_tstore)h P Move YKE _ M tstore_checked r t(conj Rows(conj(YfyG h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YfyF h x z bs pl rows n bo arr tx log builder msg fence first PairX(YfyE x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YBf f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7n x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(YfyF h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;unfold builder in Eq;injection Eq as<-.
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(Yf4N x z bs pl rows n bo arr tx log buf0 cell dir msg fence first lower owns kb 32(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Pair RM ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_introl Kgap)_ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold Ybq;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+split.
*intros i Hi;rewrite<-(Slot i Hi);apply Words;destruct Hi as[(A&_)|W];[exact A|].
right;destruct W as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*apply(Yfzr x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeXn h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
pose proof(Yfzr x z ev rec Fr Current(YfiV x z args b ls rt o C En Body)
(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QvT.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXo)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
pose proof(reached_child _ _ _ _ _ _ Hit(QiF.call_child _ _ _ _ _ _ _ Here En))as Reached.
assert(FloorEn:forall tab,Yj en tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab F0;apply Floor;exact(eq_trans(eq_sym(Slot(tx+n2w 64)%w(or_introl(Yfzt bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr)))))F0). }
pose proof(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)as RowsEn.
destruct(YfyD start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>N.le_trans _ _ _ After(FloorEn tab F0))So RowsEn Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+exact(YfyF h x z bs pl rows n bo arr tx log builder msg fence first PairX(YfyF x en z bs pl rows n bo arr tx log builder msg fence first(YfyG x en bs pl rows n bo arr tx log builder msg fence first eq_refl)PairEn)).
+split;[|exact End].
intros i Hi;rewrite<-(Slot i Hi).
destruct Hi as[(_&KeyAway&Away&b0&len&Rg&Cell)|Band].
*exact(Keep b0 len i Rg Cell Away KeyAway).
*apply(YheO start en z bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ret
M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk)FloorEn So RowsEn Body ltac:(lia)).
all:destruct Band as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9W.
Module Qc9X.
Import Qac Qaz QmA Qaq.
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
Import QbMY QDN QbNW QY QT Qag QUe QRq QGZ QayV QayU QAS QGc Qxq Qr8 QaJ QZ Qap QayX Qwo QaD Qaww QQ Qbk Qab Qai Qcr Qce Qaf Qc2 QJ Qah Qaa Q8D QN QG QaQ Qea Qayz QbN2 QbN1.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Import Qc9W Qc31 Qc9H Qar.
Theorem YheQ input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower floor kbuf address lo items outer:let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya5 s ev rec ->
(forall tab,Yj s tx 64=Word tab ->w2n tx<=w2n tab) ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->YfO s bs outer ->w2n buf<=w2n tx ->Yot s t bs outer log buf.
Proof.
intros builder D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run Seed EndBuf.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeYF input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YKh input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>Yot s y bs outer log buf).
assert(KeepTx:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords Old i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Seed as(_&_&Bt&Tk);change(w2n hp<=scratchStart)in Top.
destruct Offset as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Result:Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya5 t ev rec).
2:{ exact(proj1(proj2 Result)). }
refine(Y8e Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(Yh7 s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n tx<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(SeedH:YfO h bs outer)by(change(YfO(Yl h)bs outer);rewrite Eq;exact Seed).
destruct(YheP start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r outer
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F SeedH EndBuf Stack H Body Good)as(Ry&Py&Fields&St).
split;[exact Ry|split;[|exact St]].
intros i Offset;exact(eq_trans(Fields i(or_intror Offset)) (f_equal(fun m=>m i) (f_equal(@memory 64 _)Eq:memory h=memory s))).
Qed.
End Qc9X.
Module Qc9Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbcy QkL QbVT QcI QIx Q1Z QCV Qbk5 Qbkb Qb83 QbVs QfM Qbhs Q6P QbbE QfP QB3 QbRF Qoc QbXw QbVh QbhZ Qbhf Q8Y QbjR Qbhy Qbfq QbiC Qbi0 Qbi9 Qbd3 Qbi4 QbgO QbbA Qbi2 QbgM Qbaa QbgS Qyq QbVo QblU QblW Qdb Qar QY QT Qav QUe Qd2 Qgq Qj2 Qes Qan Qcx QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qgv Qqv QQ Qbk Qs5 Qab Qai QJ Qac Qaa QN QG Qaz Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import Qc9J Qfo Qc9X Qc9K Qc9H Qc31 QaQ Qc9I.
Theorem YheR input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns outer:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->w2n log+YJ<=w2n tx ->Yb1 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->YfO head bs outer ->w2n buf<=w2n tx ->band_state head bs tx msg fence first owns outer log buf s ->band_state head bs tx msg fence first owns outer log buf t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae guestAst _ s0 D)as Base.
assert(Align:YhG s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdA s t ev rec/\YeT s t bs tx msg fence first/\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(YAe ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YSU ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ygn8 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YJR s ev rec a _ Slot(conj Live eq_refl))). }
intros Seed EndBuf(Group&OldFrame).
destruct(Watch 72(or_introl eq_refl))as(_&Regions&_).
destruct(Regions _ Group)as(more&New&Sub).
split;[exact(Yej t bs tx msg fence first _ more New Sub)|].
destruct Layout as(ws&item&items&_&_&_&_&_&_&Rows).
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
exact(YHo head s t bs outer log buf OldFrame(YheQ input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower first(n2w 0)address lo items outer
D M Base Root Site Cut U P After Fr Gap Lo St Floor Rows Fetch Call(YyJ head s bs outer log buf Seed OldFrame)EndBuf)).
Qed.
End Qc9Y.
Module Qc9Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTY QbUw Qc9R Qc9J QbUv QbmE QbT3 Qc7S QiM Qc31 QfL QB0 QiE QbV2 Qbd QcK QY QT QU Qan QaJ QZ FrameIterationWork QbZ QQ QaK Qa6 Qai Qcr QJ Qac QoF Qaa QN QhQ QG Qaz QaQ Qae QbDb.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import SourceSemantics.
Import BBCopy Qbcy QkL QbVT QcI QIx Q1Z QCV Qbk5 Qbkb Qb83 QbVs QfM Qbhs Q6P QbbE QfP QB3 QbRF Qoc QbXw QbVh QbhZ Qbhf Q8Y QbjR Qbhy Qbfq QbiC Qbi0 Qbi9 Qbd3 Qbi4 QbgO QbbA Qbi2 QbgM Qbaa QbgS Qyq QbVo QblU QblW Qdb Qar QY QT Qav QUe Qd2 Qgq Qj2 Qes Qan Qcx QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qgv Qqv QQ Qbk Qs5 Qab Qai QJ Qac Qaa QN QG Qaz Qea.
Import Qc9S Qc9Y QaM.
Import ListNotations.
Definition YheS(done:list N) {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YU(dec_clock x)Ybu mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybu,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin) /\
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
reached YU(dec_clock x)YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~YheC(w2w op) ->List.In(w2n op)Yfr ->~List.In(w2n op)done ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->I a ->I u).
Theorem YheT input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yb1 x tx ->FLOOKUP(globals x)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->YkE x ->YfO head bs tab ->w2n buf<=w2n tx ->YheS[93]head x y bs tx msg fence first owns tab log buf ->YheJ head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main Sys At U P Cut Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Seed EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Call End Ia.
destruct(N.eq_dec(w2n op)93)as[Hit|Other].
2:{ exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn;intuition)Call End Ia). }
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(YaE _ _ _ _ Site)as H;change(clock en<=clock x-1)in H;lia).
refine(YheR input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns tab
D(proj1(YqM x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Eq Live)Fetch Call Seed EndBuf Ia).
- change(Yb1(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals x);exact Key.
Qed.
End Qc9Z.
Module Qc9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA QgJ Qbe QaB QkL QT Q2P QU Qbc QbHO QdI Qbg QMS QaD Qr1 QQ QcH Qaw Qxn QSw Qab QbB Qah Q5O Q0O QaI QaR QN Qaz QaQ Qae Qam QaW Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Import Qeb Qwc Qb8d QbMa QbMc Qqz QbMe QY QU Qr1 QQ Qac QN Qas QaQ Qae Qcp.
Import Qc9L Qc9K Qc9I Qc31 Qc9H QEG Qfo Qc9J QgF Qaq QZ.
Lemma YheU {F}(s t:state 64 F)bs tx msg fence first key(O:word 64->N->Prop)outer log buf:mapped s ->Y7 s bs tx msg fence first O ->YfR s tx key ->Ya s(strlit "k")key ->evaluate(YdZ 40 "k",s)=(None,t) ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(YE bs)(Yc6(YE bs)(YCG buf)) ->YfO s bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->Yot s t bs outer log buf.
Proof.
intros M Before(h&item&P&Slot&Tr&Width&Bound)K Run.
pose proof Before as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst h.
set(tab:=Yx item)in*.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(Yf3l true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(Ylk s t 40 "k" tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 40=Word tab)by(change(Yj(Yl en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&Ptr&R&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(Yib s en h r Entry Row)Q)). }
intros B Tx Msg Band Seed Gap EndBuf.
assert(Se:YfO en bs outer)by(change(YfO(Yl en)bs outer);rewrite Entry;exact Seed).
destruct(Yhdw en fin bs tx msg fence first tab key(n2w 1)ret outer O B Tx Msg Me(Yhg s en bs tx msg fence first O Entry Before)
(or_intror(ex_intro _(Build_record_table 40 52 56 8)(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj(or_intror(or_intror(or_introl eq_refl)))SlotE)))) (YfxL en O _ key TargetE)T Key V Body Se)as(Keep&Root).
destruct Seed as(_&_&Bt&Tk).
intros x A0;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YB,Yc6;rewrite Yhdo by lia;lia.
- apply(Keep _ _ _ B);unfold YB;rewrite Yq by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
Theorem YheV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret head region outer stop:let buf:=YE bs in
Yao s bs pl rows n bo arr tx log builder msg fence first ->YfR s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YfO head bs outer ->w2n log<=w2n stop ->w2n stop<=w2n tx ->band_state head bs tx msg fence first region outer log stop s ->band_state head bs tx msg fence first region outer log stop t.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Seed EndLog Stop(Rt&Old).
split.
{ destruct(YgRR s t bs pl rows n bo arr tx log builder msg fence first ret Prefix Cache Lo Hi After M Buf Run _ Rt)as(more&Final&Sub).
exact(Yej t bs tx msg fence first _ more Final Sub). }
apply(YHo head s t bs outer log stop Old).
set(owns:=band_owns region bs stop)in*.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt Prefix).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
intros x _;exact(f_equal(fun m=>m x)(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSB s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfR en tx buf)by(apply(Yxf s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YfgT entry z bs tx msg fence first O(Yhg en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfR entry tx buf)by(exact(Yxf en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbp entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfR u tx buf)by(exact(Yxf z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
assert(S0:YfO s bs outer)by exact(YyJ head s bs outer log stop Seed Old).
assert(Band:Yot s u bs outer log stop).
{ intros a0 W;change(memory z a0=memory s a0);rewrite(Around a0).
- exact(f_equal(fun m=>m a0)(f_equal fst Before)).
- destruct S0 as(_&_&Bt&Tk);fold buf in Tk.
destruct W as[In|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(YheU u mid bs tx msg fence first buf O outer log stop Mu(Yhg z u _ _ _ _ _ _ eq_refl Ck)Cu Key Write BsR TxR MsgR(or_introl(or_intror(conj eq_refl eq_refl))) (YyJ s u bs outer log stop S0 Band)Hi EndLog)as Bmid.
intros a0 W;rewrite(f_equal fst All:memory t=memory mid);exact(eq_trans(Bmid a0 W)(Band a0 W)).
Qed.
End Qc9a.
Module Qc9b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QwN Qjt QbVG QbVB QDN Qar QT QU QbHP QbHQ Qan Qr8 Qaj QaD QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qaa QaI QN QG Qaz Qam Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qjt QbVH QbHR QT QU Qan Qr8 QZ QaD Qa6 QbO Qai Qce QJ QaV QN QG Qaz Qau Qad.
Import Qc9N Qc9a Qc9K Qc9J Qc31 Qc9H.
Theorem YheW input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target)by(left;exact(conj High Fit)).
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Move:forall x y,Yl y=Yl x ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(Yhe6 input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr(proj1 Pre)(YyJ head en bs tab log buf Seed(proj2 Pre))Gap LogBuf EndBuf)as(New&Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)by exact(conj New(YHo head en z bs tab log buf(proj2 Pre)Frame)).
destruct(Yfgb input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi9 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfR u1 tx(YE bs))by exact(Yi9 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfR en2 tx(YE bs))by exact(Yi9 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YheV en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf
RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf(Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.
Theorem YheX input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_ext_code_of)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Y8 en ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yi guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->Ya5 z ev rec/\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After Seed LogBuf EndBuf Rows.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaN _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
- destruct(Yfgk input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&_) &_);exact Stack.
- pose proof(YaO _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YheW input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After Seed LogBuf EndBuf Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End Qc9b.
Module Qc9c.
Import Qad QZ QaQ QiN.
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
Import Qmf QaB Qjt QIx QbXh QbHN Qar QY QT QU QC1 Qcx Qap QaF QQ QbO Qbl Qac Qby Qbm QaI QN Qas QaQ QcY QhO Qbq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Import QbXl QbW3 Qc9J Qfo Qc31 Qc9H Qaz Qc9I QaR QZ Qcp Qoy Qaq QmA Ql9 Qb9 QNT Qae.
Lemma YheY {F}(s t:state 64 F)hp item addr(base limit:word 64):mapped s ->Yo s hp ->w2n hp<=w2n Yz ->YaP s hp item ->88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n(Yx item) ->YgS1 s t(Yx item)addr ->forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Hi R L Gap Cap Ord[E|(en&fin&ret&Start&End&T&K&V&SetCall)]a Lo Up.
- exact(f_equal(fun x:state 64 F=>memory x a)E).
- rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Start:memory en=memory s).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Start;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Start;exact H).
assert(Re:Ybd en hp item)by exact(proj1(Yib s en hp item Start R)).
set(X:=fun b len=>b=base/\len=w2n limit-w2n base).
assert(A:Yaw X item).
{ intros b len c n[-> ->]Seg;pose proof(Yt4 s hp item c n(proj1 R)Seg).
unfold YV;lia. }
exact(Ykr en fin hp item addr(n2w 1)ret Re He Hi Me T K V SetCall base(w2n limit-w2n base)a
L ltac:(lia)ltac:(lia) (proj1(Yfk X item)A _ _(conj eq_refl eq_refl))ltac:(unfold YB;lia)).
Qed.
Lemma YheZ {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck head region tab buf:mapped s ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YEe ck,s)=(None,t) ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n tx ->w2n buf<=w2n tx ->Yby s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Bal Addr C E(_&_&Bt&Tk)Gap LogEnd EndBuf(Ord&_)Base(Rt&Old).
destruct(YgNo s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Bal Addr C E _ Rt)as(more&R&Sub).
split;[exact(Yej t bs tx msg fence first _ more R Sub)|].
destruct Bal as(N&Ix&LF&LH).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(Yc5 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yi guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YgS2 s t en z _ _ eq_refl Ft(YgS4 en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))as Event.
pose proof Lay as(H&_&Max&BL&TL&MF&Fst&Limit&_).
pose proof(proj2(proj2 LF))as((fl0&Rows0) &Links0).
pose proof(YxR s bs tx hp msg fence first _ ev fl0 a b(proj1(proj2 LF))H Rows0(proj1 Links0)(proj2 Links0))as(_&_&_&_&Ra&_).
assert(Off:w2n tx<=w2n(Yx a))by(rewrite TA,(proj1 Links);lia).
pose proof(YheY s t hp a _ bs tx M H Max Ra Base ltac:(lia)ltac:(lia)Off Event)as W.
intros x A;rewrite W;[exact(Old x A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9c.
Module Qc9d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QW6 QbHS QbVB QOZ QDN QbVJ QbHN Qar Qe0 QT QU Qkd Qnm Qav Qan Qr8 QZ QcA Qaj QnW QaD QgB QaU Qbn Qqv QdV QQ QbS Qa6 QbO QeF Qab Qai Qce QJ QeI Qaa QN QkC QG Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc9J Qc9N Qc9c Qc9P Qc9K Qc9H Qc31 Qaz QmA Qaq QEL Qac.
Theorem Yhea input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(panLang.DecCall(if ext then strlit "code" else strlit "a")(YQp ext)(YwP ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->
(Yeh(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yak bs tx ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yby h msg ->88<=w2n bs ->let Rows:=band_state head bs tx msg fence first region tab log buf in(ext=true ->forall en z v aa ak,reached main sys(YA7 ext)en ->Y8 en ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YA7 ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya5 z ev rec/\Rows z) ->Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After Seed Gap Bound Buf Warm Base Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Move:forall x y,Yl y=Yl x ->Rows x ->Rows y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
assert(Operand:forall x y,Yln x y ->Rows x ->Rows y).
{ intros x y(G&Dom&Byte&Words);exact(Y4X head x y bs tx msg fence first region tab log buf Seed(proj2 Order)Buf Dom Byte ltac:(now rewrite G)Words). }
assert(Stack:forall stmt x y fuel out,Yeh(effect_function YcH fuel)stmt=true ->mapped x ->Ya5 x ev rec ->evaluate(stmt,x)=(out,y) ->YaX out ->Rows x ->Rows y).
{ intros stmt x y fuel out Check Mx St RunX Flow.
destruct(Ytj stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom&_&Byte&_).
exact(Y4X head x y bs tx msg fence first region tab log buf Seed(proj2 Order)Buf Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words). }
destruct(YfgN _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(Operand h t Done Init)|apply(Move l1 t F1)].
pose proof(Operand h u1 Keep1 Init)as Rows1.
destruct(YfgQ _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Move l2 l1 F2).
pose proof(Operand u1 u2 Keep2 Rows1)as Rows2.
destruct(YfgO _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(Operand u2 l2 Done Rows2)|apply(Move l3 l2 F3)].
pose proof(Operand u2 u3 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3(proj1 LF3)E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxE u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Warm4:Yby u4 msg).
{ pose proof(proj1 Init)as(hp&_&_&_&_&_&Hi&_&_&_&Mf&Fh&_).
change(w2n hp<=scratchStart)in Hi.
refine(Yrv h u4 msg ltac:(pose proof(w2n_lt hp);lia)_ Warm).
intros x Cell;unfold YB in Cell.
rewrite(proj2(proj2(Ytj chg u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3)E Logic.I))x ltac:(lia)).
destruct Keep1 as(_&_&_&W1);destruct Keep2 as(_&_&_&W2);destruct Keep3 as(_&_&_&W3).
rewrite W3,W2,W1 by lia;reflexivity. }
pose proof(YheZ u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")head region tab buf M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed Gap ltac:(lia)Buf Warm4 Base Rows4)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(YwP ext)=Some([(strlit "addr",One)],(YA7 ext,YQp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(YwP ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhT(YwP ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Move last l3 Ft).
pose proof(Yjq u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YA7 ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Move u5 en eq_refl Rows5).
assert(HZ:Ya5 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yd6 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Yf5 en bs tx _(YdO u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
destruct(Yhe6 input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _
Kp Kb Kaddr(proj1 RowsE) (YyJ head en bs tab log buf Seed(proj2 RowsE))Gap Bound Buf)as(New&Frame).
exact(conj New(YHo head en z bs tab log buf(proj2 RowsE)Frame)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Stack T u6 last 3%nat r Ct(path_mapped _ _ _ _ Ms Next)
(Yh7 z u6 ev rec eq_refl(proj1 HZ))Tail Lf(Move z u6 eq_refl(proj2 HZ))).
Qed.
End Qc9d.
Module Qc9e.
Import Qc9b Qac QbVI QUU Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QbVK QbHS QbMY QbSI QDN QT Qan Qr8 QaJ Qaj QaD Qqv QdE QQ Qa6 QbO Qbk Qfq Qab Qai QJ QaV Qaa QN QGf QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Local Opaque dispatcher.
Import Qc9d Qc9J Qc9P Qc31 QmA.
Theorem Yheb input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yby s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call Seed LogBuf EndBuf Warm Base Old.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YA5)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&ByteEq&Keys&_)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(Y4X head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Y8e Q Keep main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yfgm input ctxt s0 k _ YCF Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgm input ctxt s0 k _ hash_tail Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgm input ctxt s0 k _ size_tail YBz true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[|split;[|exact(proj1 Ly)]].
2:{ pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Old)as Ih0.
assert(Wh:Yby h msg)by(change(Yby(Yl h)msg);rewrite Eq;exact Warm).
destruct Kind as[->|[->| ->]].
- exact(Yhea input ctxt s0 k _ YCF Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_balance_shape(proj1 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate)Ih0).
- exact(Yhea input ctxt s0 k _ hash_tail Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_extcodehash_shape(proj2 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate)Ih0).
- refine(Yhea input ctxt s0 k _ size_tail YBz true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base _ Ih0).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YheX input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' head region tab buf
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Seed LogBuf EndBuf Rows).
}
destruct Kind as[->|[->| ->]].
- exact(YgM3 input ctxt s0 k _ YCF Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- exact(YgM3 input ctxt s0 k _ hash_tail Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- refine(YgM3 input ctxt s0 k _ size_tail YBz true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YgM0 input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End Qc9e.
Module Qc9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbcy QkL QbVT QcI QIx Q1Z QCV Qbk5 Qbkb Qb83 QbVs QfM Qbhs Q6P QbbE QfP QB3 QbRF Qoc QbXw QbVh QbhZ Qbhf Q8Y QbjR Qbhy Qbfq QbiC Qbi0 Qbi9 Qbd3 Qbi4 QbgO QbbA Qbi2 QbgM Qbaa QbgS Qyq QbVo QblU QblW Qdb Qar QY QT Qav QUe Qd2 Qgq Qj2 Qes Qan Qcx QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qgv Qqv QQ Qbk Qs5 Qab Qai QJ Qac Qaa QN QG Qaz Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import Qc9Q Qc9Z Qc9J Qc31 Qaz QaM.
Import ListNotations.
Import Qc9e QmA.
Theorem Yhec input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yby s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)
(ws&item&items&Work&_&Placed&Loc&Prefix&_&Rows)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
exact(Yheb input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items head region tab buf
D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
Qed.
Theorem Yhed input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yby x msg ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->88<=w2n bs ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YheS[49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YheS[71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Base Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|[E|Bad]]];[apply Ne;left;auto|apply Ne;right;left;auto|apply Ne;right;right;auto|contradiction]. }
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaE _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhec input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Kind Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(Yby(Yl en)msg);rewrite Eq;exact Warm.
Qed.
End Qc9f.
Module Qc9g.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QbHS QZI QbHT Qwd QKY QOZ QDN QbVJ QbHN Qpi Qar Qe0 QY QU Qav Qr8 Qe7 QcA QbK Qaj QnW QaD QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai QJ Qac Qah Qbm Qaa QN QG Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qce Qc9P Qc9J Qc31 Qc9c Qaz QmA Qa6 Qap QEL Qaq Qe0.
Lemma Yhee {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yln x y ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf(G&Dom&Byte&Words).
exact(Y4X head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte ltac:(now rewrite G)Words).
Qed.
Lemma Yhef {F} stmt(x y:state 64 F)ev rec fuel out head bs tx msg fence first region tab log buf:YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yeh(effect_function YcH fuel)stmt=true ->mapped x ->YH ev ->Ya5 x ev rec ->evaluate(stmt,x)=(out,y) ->YaX out ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Check Mx Fr St RunX Flow.
destruct(Ytj stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom&_&Byte&_).
exact(Y4X head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words).
Qed.
Theorem Yheg input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yby h msg ->88<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->band_state head bs tx msg fence first region tab log buf h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\band_state head bs tx msg fence first region tab log buf t/\(Ydw h ev ->YhI h t ev rec) \/YzX(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\band_state head bs tx msg fence first region tab log buf u/\(Ydw h ev ->YhI h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Before After Seed LogBuf EndBuf Warm0 Base Ord KeyGap Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydw h ev ->YhI h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Yfgn h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(Yhee head h t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf H Rows)|intro Al;exact(YpR h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(Yhee head h u3 bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf H3 Rows)as Rows3.
assert(G3:Ydw h ev ->YhI h u3 ev rec)by(intro Al;exact(YpR h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeh(effect_function Ytd 2)Yfe=true)by(vm_compute;reflexivity).
assert(Ch:Yeh(effect_function YcH 2)Yfe=true/\
keeps_local(strlit "addr")Yfe=true/\keeps_local(strlit "acc")Yfe=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(band_state_frame head l3 t bs tx msg fence first region tab log buf F3(Yhef Yfe u3 l3 ev rec 2 _ head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(YmR h l3 t ev rec(f_equal(@Yy _)F3)).
exact(YGs h u3 l3 ev rec(G3 Al)(YDy Yfe u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygc h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YPp h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfe 2 _ Cc M3 B3 E Lf). }
pose proof(Yhef Yfe u3 u4 ev rec 2 _ head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first Yfe 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YfhA u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGV u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
assert(Warm4:Yby u4 msg).
{ pose proof(proj1 Rows)as(hp&_&_&_&_&_&Hi&_&_&_&Mf&Fh&_).
change(w2n hp<=scratchStart)in Hi.
refine(Yrv h u4 msg ltac:(pose proof(w2n_lt hp);lia)_ Warm0).
intros x Cell;unfold YB in Cell.
rewrite(proj2(proj2(Ytj Yfe u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3)E Logic.I))x ltac:(lia)).
exact(proj2(proj2(proj2 H3))x ltac:(lia)). }
pose proof(YheZ u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")head region tab buf
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed KeyGap ltac:(lia)EndBuf Warm4 Base Rows4)as Rows5.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysz Yfe u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc5 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGV,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YpR h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YGs h u3 u4 ev rec(G3 Al)(YDy Yfe u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End Qc9g.
Module Qc9h.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QDN Qag Qh7 QM1 Qr8 QbK Qye QaD QQ QbO Qi2 QJ Qb53 QN Qdv QG Qae Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc9J Qc9P Qc9g Qc31 Qa6 QoF.
Example expand_catalog_frame:List.Forall YdH4 YiF.
Proof. repeat(apply Forall_cons;[unfold YdH4;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma Yheh {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head region tab buf:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yh ->reached QG.entry_call start site x ->mapped x ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args Yda ls rt ->evaluate(Yda,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->YfO head bs tab ->Yak bs tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros Seed Ord EndBuf Rows.
refine(Y4X head x t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Dom Be _ Low Rows).
intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed&Ok).
exact(Yar key YdGy Closed(Yda,u) (proj1 M)Ok _ t Body).
Qed.
End Qc9h.
Module Qc9i.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QZI QbVi QbHY QbVj QbSJ QbVH QbHR Qwd QKY QDN Qar QT QU Qnm Qh7 Qan Qr8 Qe7 QZ QbK Qaj Qye QaD QaU QQ Qa6 QbO Qab Qai QJ QaV Qac Qah Qbm Qaa QN QbGR QG Qd3 Qaz Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc9J Qc9P Qc9g Qc31 Qa6 QoF Qc9b Qc9h QmA.
Theorem Yhei input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let fb:=Yi guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yak bs tx ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yby h msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf h ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\band_state head bs tx msg fence first region tab log buf t/\(Ydw h ev ->YhI h t ev rec) \/YzX fb h ev(strlit "warm_after_charge") /\YzX fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h Yz2 u/\mapped u/\Yad u ev/\Y8 u/\
Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\band_state head bs tx msg fence first region tab log buf u/\(Ydw h ev ->YhI h u ev rec) /\
evaluate(Yz2,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Seed LogBuf EndBuf W0 Floor Rows Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yheg input ctxt s0 k YxI h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Root Buf Bh U P Before After Seed LogBuf EndBuf W0 Floor Order KeyGap Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold YxI in S,Rx.
destruct(YkV _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y9A x last o M E Good). }
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBL x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc5 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(Yheh start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head region tab buf
C Hit M Bx Bf Ba Ent Eval Seed Order EndBuf RowsX)as RowsY.
destruct(Y5c start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygc h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaK in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh1 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaO _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YheW input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After Seed LogBuf EndBuf(band_state_frame head y en bs tx msg fence first region tab log buf Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(Yfgj input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfer input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yi guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:Ydw h ev ->YhI h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Yda dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Yr0 start dx C Inside)as(amount&Arg&Small).
pose proof(YZU start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al)
(proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(YmR h y u5 ev rec(f_equal(@Yy _)Frame)Gy)as G5.
refine(YpR h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygc h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(band_state_frame head z u bs tx msg fence first region tab log buf eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End Qc9i.
Module Qc9j.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QbHS QZI Q8z QOZ QDN Qo3 QbCr Qe0 QT Qnj QbHZ Qr8 QbK QaD QaU Qbn Qk9 QQ QbO QeF Qab Qce Qao QJ Qbu Qah Qby QN QkC Qd3 Qam.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc9J Qc9P Qc9g Qc31 Qa6 QoF QbVl.
Lemma Yhej {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r head region tab buf:YfO head bs tab ->Yak bs tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->panSem.code x=Yh ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yh(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yi guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ykm _(YjV 6)(Yi guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPa x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfPt x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(YeX x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(Yhee head x z bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(YfhD x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YSu x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma Yhek {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head region tab buf:YfO head bs tab ->Yak bs tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->mapped x ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(Yz2,x)=(r,z) ->Yaf r ->Ya5 z ev rec/\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\band_state head bs tx msg fence first region tab log buf u).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y4W h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yem s t ev E Fp)(Yhee head s t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcF copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yhej u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o head region tab buf Seed Ord EndBuf K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yux copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkV _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I&_&K).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeh(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YPp h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(Yhef copy_pc y z ev rec 3 r head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf CheckPC My Fr St R Lf K).
Qed.
End Qc9j.
Module Qc9k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjt QbVk QbSO QbSP Q8z QbVl QbMY QDN QT Qkd Qan Qr8 QaJ QaF QbK Qaj QnW QaD QaU Qqv QdE QdV QQ Qa6 QbO Qbk Qfq Qab Qai Qce Qao QJ QaV Qac Qah Qaa QN QG Qd3 Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Local Opaque dispatcher.
Import Qc9J Qc9P Qc9g Qc31 Qa6 QoF Qc9i Qc9j QmA QbVm QbMY.
Theorem Yhel input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
Yd9 h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_extcodecopy)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yby h msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf h ->evaluate(Yi guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->Ya5 y ev rec/\band_state head bs tx msg fence first region tab log buf y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(Yhei input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y66 h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(Y8E h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(Yhek u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head region tab buf Seed Order EndBuf Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(Yh7 last y ev rec(f_equal(@Yy _)Frame)St)(band_state_frame head last y bs tx msg fence first region tab log buf Frame Cl)).
Qed.
Theorem Yhem input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
Yd9 s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,s)=(None,t) ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yby s msg ->88<=w2n bs ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Cells Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&ByteEq&Keys&_)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(Y4X head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Y8e Q Keep main sys s t ev rec 60 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 8)At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
pose proof(YjZ s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yik s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Rows)as Ch0.
change(reached main sys(Yi guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yi guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yjq s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yy _)Eq)Buf)as Bh.
assert(Rh:Yd9 h).
{ intros child A;change(Yyk(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
assert(Wh:Yby h msg)by(change(Yby(Yl h)msg);rewrite Eq;exact W0).
destruct(YgMs input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Cells)Run Good)as(Stack&Ry);refine(conj Ry(conj _ Stack)).
destruct(Yhel input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Seed LogBuf EndBuf Wh FloorBs Ch0 Run Good)as(_&By);exact By.
Qed.
End Qc9k.
Module Qc9l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbcy QkL QbVT QcI QIx Q1Z QCV Qbk5 Qbkb Qb83 QbVs QfM Qbhs Q6P QbbE QfP QB3 QbRF Qoc QbXw QbVh QbhZ Qbhf Q8Y QbjR Qbhy Qbfq QbiC Qbi0 Qbi9 Qbd3 Qbi4 QbgO QbbA Qbi2 QbgM Qbaa QbgS Qyq QbVo QblU QblW Qdb Qar QY QT Qav QUe Qd2 Qgq Qj2 Qes Qan Qcx QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qgv Qqv QQ Qbk Qs5 Qab Qai QJ Qac Qaa QN QG Qaz Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import Qc9Q Qc9Z Qc9J Qc31 Qaz QaM.
Import ListNotations.
Import Qc9k QmA.
Theorem Yhen input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,s)=(None,t) ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yby s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Ready Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)
(ws&item&items&Work&_&Placed&Loc&Prefix&_&Rows)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
intros Seed LogBuf EndBuf W0 FloorBs.
exact(Yhem input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items head region tab buf
D Ready Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows).
Qed.
Theorem Yheo input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yby x msg ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YkE x ->88<=w2n bs ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YheS[60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YheS[49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Fuel Base Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=60))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaE _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhen input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D(proj1(YqM x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(Yby(Yl en)msg);rewrite Eq;exact Warm.
Qed.
End Qc9l.
Module Qc9m.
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
Import Qwc Qb6 Qb9G Qb92 Qar Qcs QT Qag Qav Qb9E Qb8r QO9 Qan Qr8 Qaj QaD QfX QQ Qcz Qab Qai Q2M Qao QJ Qcn Qaa QN Qaq QG Qaqh Qb9F Qars Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qc9J Qc9K Qc31 QbgY Qbd QcK Qbq QZ Qaz QaQ QaW QY Qas Qc9L.
Theorem Yhep input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=Yf5U s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YEI s X ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YfO head bs outer ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Init Gap EndBuf(Own&Old).
pose proof Rs as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
split;[exact(YgnM input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time _ Own)|].
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=YJ)by reflexivity|| (vm_compute;discriminate).
assert(W:forall b len a,X b len ->YB b len a ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf5T input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
pose proof RM as(h&os&fs&ws&Lay).
destruct(YyJ head s bs outer log buf Init Old)as(Slot&_&Bt&Tk).
intros a Wd;rewrite<-(Old a Wd).
destruct Wd as[Inside|[-> | -> ]].
- apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold YB;lia|lia|lia|lia|lia].
- apply(W bs 80(bs+n2w 32)%w);[left;left;auto| |lia|lia|lia|];unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Block&_).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre&tail&Pre&Last&Eold).
destruct(Ybn s bs block_rows pre(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq& ((_&Q) &_)).
change(Yj s bs 32=Word(Yx q))in Q.
assert(Addr:Yx q=outer)by congruence.
apply(W outer 88(outer+n2w 56)%w).
+left;right;right;right;right;exists q;split.
*exists h,os,fs,ws;split;[exact Lay|split;[exact Ext|]].
apply in_or_app;right;apply in_or_app;left;apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq;apply in_elt.
*left;auto.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+lia.
+lia.
+lia.
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9m.
Module Qc9n.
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
Import Qeb QaA QgJ QbMa QbMb Qwc QbMc Qb6 Qqz QbNI QbMe Qar QY QT QU QnK Qr8 QaD QQ Qa6 Qs4 Qac QiI QN Qas Qaz QK9 QaQ Qae Qbq QaW Qcp Q9Q Qbgk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qc9L Qc9K Qc9I Qc31 Qc9H QEG Qfo Qc9J QgF Qaq QZ QbgW.
Theorem Yheq {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result outer region:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->Ygz s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->YfO head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Ready Before Rows K Run Init Gap EndBuf(Rx&Old).
set(X:=band_owns region bs buf)in*.
split.
{ exact(Ygnx head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result M After Ready Before Rows K Run X Rx). }
assert(Seed:YfO s bs outer)by exact(YyJ head s bs outer log buf Init Old).
intros x A0;rewrite<-(Old x A0).
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(Yij s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YgnV s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoV s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(Yib s en h r Entry Row)Q)). }
assert(Band:O(YE bs)(Yc6(YE bs)(YCG buf)))by(right;right;split;reflexivity).
assert(Se:YfO en bs outer)by(change(YfO(Yl en)bs outer);rewrite Entry;exact Seed).
destruct(Yhdw en fin bs tx msg fence first tab key(n2w 1)ret outer O BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (YfxL en O tab key TargetE)T Key V Body Se)as(Keep&Root).
destruct Seed as(_&_&Bt&Tk).
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YB,Yc6;rewrite Yhdo by lia;lia.
- apply(Keep _ _ _ BsR);unfold YB;rewrite Yq by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
Theorem Yher {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L outer region:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->Yak bs tx ->G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",s)=(None,t) ->YfO head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Order Before Rows K Run Init Gap EndBuf(Rx&Old).
set(X:=band_owns region bs buf)in*.
split.
{ exact(YgnK head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L M After Order Before Rows K Run X Rx). }
assert(Seed:YfO s bs outer)by exact(YyJ head s bs outer log buf Init Old).
intros x A0;rewrite<-(Old x A0).
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(Yij s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybn s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yx item).
set(key:=YE bs).
destruct(Ylk s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YfxP en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:YfxK en O tab key).
{ exact(Yfyk head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
assert(Band:O(YE bs)(Yc6(YE bs)(YCG buf)))by(right;right;split;reflexivity).
assert(Se:YfO en bs outer)by(change(YfO(Yl en)bs outer);rewrite Entry;exact Seed).
destruct(Yhdw en fin bs tx msg fence first tab key(n2w 1)ret outer O BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body Se)as(Keep&Root).
destruct Seed as(_&_&Bt&Tk).
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YB,Yc6;rewrite Yhdo by lia;lia.
- apply(Keep _ _ _ BsR);unfold YB;rewrite Yq by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
End Qc9n.
Module Qc9o.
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
Import QbgV QbNC QGo Qjp QbMi QbMh Qwc Qb6 Qqz QDN QbNB QbNJ QbN0 QbNI QbgW QbEl QbEj Qar QT QBQ QU Qbc QdI FirstDirectRows Qvl Qan Qr8 Qh2 QaD QQ Qa6 Qs4 Q5I Qac QN SiteTracker Qaz Qbv QFs Qay.
Import Q9Q.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qc9n Qc9J Qc9K Qc9I Qc31 Qc9H QZ.
Theorem Yhes {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb outer region:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->YfO head bs outer ->w2n log<=w2n buf ->band_state head bs tx msg fence first region outer log buf c ->exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
band_state head bs tx msg fence first region outer log buf mid/\
Ya mid(strlit "addr")addr/\Ygz mid bs addr/\YbG mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound(Own&Old).
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Yb8 c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
refine(YJp c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
assert(I:band_state head bs tx msg fence first region outer log buf x1).
{ split;[exact(Pre _ Own)|].
intros a W;change(memory z1 a=memory head a).
rewrite(U1 a);[exact(Old a W)|].
destruct Init as(_&_&Bt&Tk).
destruct W as[In|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Gx:G x1).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(Yher head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items outer region
Mx After Order Gx _(YaS _ _ _)Mark Init Gap Bound I).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
- split.
+destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgnZ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YhU c c1 bs addr eq_refl Key))as Kz.
exact(Ygnb x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(YhU z1 x1 bs addr eq_refl Kz) (YQ _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfyo head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(Yfym head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qc9o.
Module Qc9p.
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
Import QGo Qjp Qwc Qb6 Qqz QDN QbNH QbNG QbNJ QbgW QbgX QbEl QbNO QbgY Qar QT QU Qan Qr8 QaD QlU QQ Qa6 Qs4 Q5I Qab Qai Q2M QfZ QJ Qb8 Qac Qaa QN SiteTracker QG Qaz QbNT Qbv QdX.
Import Q9Q Qbgk Qbgf.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qc9m Qc9o Qc9n Qc9J Qc31.
Theorem Yhet input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygz c bs addr ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YfO head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf c ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Yhes head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region
Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound Live)as(mid&last&L&End&Close&Prefix&A&Km&Cm&Gm&Rm).
refine(band_state_frame head last t bs tx msg fence first region outer log buf Close _).
pose proof(Yac _ _ _ _ L)as Reached.
destruct(Yfzl Yfz c mid last addr v Reached(proj1(path_mapped _ _ _ _ M Reached))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(band_state_frame head mid last bs tx msg fence first region outer log buf Frame Prefix).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Ygnw head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YhU mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Yheq head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region(path_mapped _ _ _ _ M AtMark)After(YhU mid mark bs addr Entry Km)Gk Rk K Write Init Gap Bound(band_state_frame head mid mark bs tx msg fence first region outer log buf Entry Prefix))as Updated.
refine(band_state_frame head done_ last bs tx msg fence first region outer log buf Exit _).
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcK mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhU mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(Yfz,c)))<=clock(snd(evaluate(Ycq,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YEn _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(Yhep input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (NOrder nib Nib)_ Read Timed Init Gap EndBuf(band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+destruct Order;lia.
+apply(YF7 input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfyh before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End Qc9p.
Module Qc9q.
Import Qcz QdD Qas Qb9G.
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
Import QGo Qjp Qwc Qb6 Qqz QbNE QbNF QDN QbNG QbgZ QiA Qar QY QT Qan Qr8 Qap QaD QdE QQ Qa6 Qs4 Q5I Qab Qai Qao QJ Qb8 Qaa QN SiteTracker QG Qaz Qbv QdX Qad.
Import QbZ8 QbNU QU Q9Q Qbgj Qbgl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qc9J Qc9P Qc9p Qc31 QZ.
Theorem Yheu input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yaw(YI9 pl)cache ->G h ->R h ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YfO head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf t/\G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygns head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgVE h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(Yfyf h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(Yfyg x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
exact(Yhet input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb outer region D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
exact(Ygo1 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End Qc9q.
Module Qc9r.
Import QzJ.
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
Import QaA QbgV QbMi QbMh Qwc Qb6 Qqz QDN QbN0 QbN7 Qar QB4 QhF Qb5 QY QT QBQ Quw QdI FirstDirectRows Qvl QCy Qr8 Qap QaD QFY QQ Qa6 QgH Qaw QaC Qac Qby QiI QaI QN Qas Qaz Qbv QFs QaQ QuY Qa3 Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Import Qc9c Qc9J Qbgb QbXl Qc31 QZ.
Lemma Yhev {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v outer region:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YfO head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf c ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run Init Bound EndBuf(Own&Old).
split;[exact(YgnQ head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run _ Own)|].
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yh)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yh)by exact C;rewrite Cst,YDa in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD9 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yiv c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbE _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yh)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeZ2 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8U x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(YhM z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YUi e hp fl ev msg old fresh warm a b _ Wm Gr(Yiv z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
change(Yj e msg 160=Word(Yx b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Event:YgS1 e u2(Yx b)(YE bs)).
{ right;exists e,u2,v2;exact(conj eq_refl(conj eq_refl(conj T(conj K(conj V Run2))))). }
assert(High:w2n tx<=w2n(Yx b)).
{ destruct WarmOrder as(A&B).
unfold Yaa in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Yaa(memory e)msg 152)+88<=w2n(Yx b))in B;lia. }
pose proof Layout as(_&_&_&_&_&_&MF&FH&_).
pose proof(YheY e u2 hp b _ bs tx Me Hp Lim Tb2 ltac:(lia)ltac:(lia)ltac:(lia)High Event)as W.
destruct Init as(_&_&Bt&Tk).
intros x A0;rewrite(f_equal(@memory 64 _)Final:memory(YcQ c u1(strlit "k"))=memory u2).
rewrite W;[change(memory z1 x=memory head x);rewrite(U1 x);[exact(Old x A0)|]| |].
all:destruct A0 as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9r.
Module Qc9s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbgV QOZ Qwc Qb6 QbHl Qqz QbN3 QbHm QDN QbHn Qbgb Qar QT Qa2 Quw Qvl QAS Qr8 QZ Qap Qh2 QaD QdE QQ Qa6 Qbb Qab Qih Qao QJ QN SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yi guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qc9r Qc9J Qc31 QZ.
Theorem Yhew {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v outer region:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yi guestFn_op_sload)h site x ->YN site f args ->YF4 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->G x ->R x ->YfO head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf y.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx Init Bound EndBuf Live.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YF4 in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiS h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
exact(Yhev head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v outer region ltac:(lia)Mx Fr Ex Sx(Yiv x c fl ev a' b' eq_refl Car)L
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Init Bound EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
assert(Foot:globals y=globals x/\
((forall u,w2n u+8<=w2n Yz ->memory y u=memory x u) \/YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YWb x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(Ywr guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
destruct(YKi c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En QAS.charge_lookup)as ->.
destruct(YID c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yz)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
destruct Live as(Own&Old).
split.
- refine(YJp x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ _ Own).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
- pose proof RM as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
destruct Init as(_&_&Bt&Tk).
intros u A;rewrite<-(Old u A).
destruct W as[Heap|[Key|Block]];[apply Heap|apply Key|apply Block].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9s.
Module Qc9t.
Import Qcz QdD Qas Qb9G.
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
Import panLang.
Import QiX Qei Qbe QbgV Qjp QbMi Qwd QB3 QOZ QbN2 Qwc Qb6 QbN3 QbN6 QbNV Qbga QbHr QbNE Qbgc QDN QbNG QbHn QbNW QiA Qar QY QT Qa2 Qan Qr8 Qap QaD QaU QdE QQ QbS Qa6 QB2 Qfb Qs4 Qxn Qab Qai QdT QJ Qb8 Qah Qb53 Qaa Qm3 QN SiteTracker QG QEL Qaz Qbv Qae QdX Qad.
Import QbZ8 Qj2 Q9Q Qbgj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y28=true.
Proof. vm_compute;reflexivity. Qed.
Import Qc9J Qc9P Qc9p Qc31 QZ Qc9q Qc9s.
Theorem Yhex input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaw(YI9 pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->YhG h ev rec ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->YfO head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf h ->band_state head bs tx msg fence first region outer log buf t/\R t/\YdA h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Init LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfie h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>band_state head bs tx msg fence first region outer log buf y).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
split.
{ refine(Y4X head x y bs tx msg fence first region outer log buf Init(proj2 Order)EndBuf Dom Byte _ _ Hx).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:Yln x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(Yyr x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(Y06(Yi guestFn_op_sload)h Q Move YM9 _ M sload_checked r t(conj IH(conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YM9 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ refine(Y4X head x z bs tx msg fence first region outer log buf Init(proj2 Order)EndBuf Dom Byte _ LowW LiveX).
intros name In;apply Keys;apply in_or_app;now right. }
split.
{ refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbV 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(Ywr guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Ygnq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Own&Old);split.
+pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ _ Own).
intros u _ I _;exact(Words u I).
+destruct Init as(_&_&Bt&Tk).
intros u A;rewrite<-(Old u A);apply Words.
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply bool_decide_spec in Ch.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(Yheu input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v outer region D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)Init LBuf EndBuf LiveX)as(Keep&Rest).
exact(conj Keep Rest).
+assert(Allowed:YF4 f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Ygnr head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
exact(Yhew head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v outer region M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx Init LBuf EndBuf LiveX).
Qed.
End Qc9t.
Module Qc9u.
Import Qb9H QbNb QlU.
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
Import extra.
Import QbMV QGo Qjp QB3 Qwc QB0 Qb6 Qqz QbMY QbMS Qbgd QbNX QbNE QDN QbNG QbMR QbHy QbHz QbHx Qar QY QT Qag QUe Qfa QRq QayV QayU Qan Qr8 QaJ Qap Qwo QaD Qaww QdE QQ Qs4 Qxn Q5I Qab Qai Qce Qaf Qc2 QJ QaV Qb8 Qah Qaa Q8D QN SiteTracker Qdv QG Qaz Qbv Qae QdX.
Import QbZ8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qc9J Qc9P Qc9p Qc31 QZ Qc9t Q9Q.
Theorem Yhey input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->(YLV start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ygz s bs target ->Yba start ws ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Yks pl bs msg cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->YfO head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run OuterInit LBuf EndBuf IH.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
destruct HeadPath as(phead&AtHead).
pose proof(Ykk input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YAL pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=band_state head bs tx msg fence first region outer log buf).
assert(KeepBand:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&ByteEq&Keys&_)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region outer log buf F Start).
- exact(Y4X head x y bs tx msg fence first region outer log buf OuterInit(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Y8e Q KeepBand main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))Before After _ Run))).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sload)h)in Body.
change(evaluate(Yi guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
assert(Entry:Yfwx start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(Yfye head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yac _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(Yfap _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(Yfwz input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfwe start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfit start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfiw input ctxt s0 k x(w2n rec)D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(YcE s ev rec(proj1 Live))(Yfwb input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcE s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfir input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(Yhex input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r outer region D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(YhU s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End OuterInit LBuf EndBuf(band_state_frame head s h bs tx msg fence first region outer log buf Eq IH))as(Reserve&Ry&Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
exact Reserve.
Qed.
End Qc9u.
Module Qc9v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjh BBCopy QbZ8 QB3 Qoc Q8O Qbb5 Qbd3 QbbA QbgU Qbai Qq8 QbZo Qbge QbZp QbZt Qyq QbXP Qty Qar QT Qav QUe Qan Qcx QaJ QZ QaF Qaj QaD QoT QQ QmA Qbk Qai QJ QN QG Qaz Qea QdX.
Import QbbE Q8Y Q9Q Qbgi Qbgm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import BBCopy Qbcy QkL QbVT QcI QIx Q1Z QCV Qbk5 Qbkb Qb83 QbVs QfM Qbhs Q6P QbbE QfP QB3 QbRF Qoc QbXw QbVh QbhZ Qbhf Q8Y QbjR Qbhy Qbfq QbiC Qbi0 Qbi9 Qbd3 Qbi4 QbgO QbbA Qbi2 QbgM Qbaa QbgS Qyq QbVo QblU QblW Qdb Qar QY QT Qav QUe Qd2 Qgq Qj2 Qes Qan Qcx QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qgv Qqv QQ Qbk Qs5 Qab Qai QJ Qac Qaa QN QG Qaz Qea.
Import Qqz Qc9u Qc9J Qc31 Qc9Z Qwc QaM.
Theorem Yhez input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n(YE bs)+64<=w2n log ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low After Key Kpl PL Layout(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae guestAst _ s0 D)as Base.
assert(Align:YhG s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct Layout as(ws&cache&items&Work&_&_&Loc&Prefix&Sep&Rows).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Saved ev Ev))as(cm&target&Ptr&Cell&Slot&Account).
exact(Yhey input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak ws kb cache items cm target tab region D M Base Root Site Time U P Sponge Nib HeadPath(or_intror Kpl)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl Slot)Ptr Cell Account Work Prefix Sep Loc Rows G Fetch Call).
Qed.
Import ListNotations.
Theorem Yhf0 input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->FLOOKUP(globals x)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YeA bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YkE x ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YheS[84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YheS[60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=84))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaE _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhez input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab
D(proj1(YqM x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Nib HeadPath KeyGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G)O BA Low After Key Kpl PL(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Ynu bs tx msg fence first x en Eq Read)Seed LogBuf EndBuf Ia).
Qed.
End Qc9v.
Module Qc9w.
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
Import QY QT Qag QU QRo Qe5 Qd2 Qcc QaJ QZ QbD Qap QaF QaU QQ Qbk QaE Qce QJ Qac Qil QN QGf QbEw Qat Qgx.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Import QoF Qc9J Qc31 Qc9P Qaz.
Lemma Yhf1 {F} (op:N) (Kind:List.In op Yfb7)main(start a out:state 64 F)ev rec head bs tx msg fence first region tab log buf:Ya5 a ev rec ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->let I:=band_state head bs tx msg fence first region tab log buf in
let Q:=fun y:state 64 F=>I y/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y in(forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl a ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->I y) ->evaluate(YA,a)=(None,out) ->I out.
Proof.
intros Live Site Fetch M Fe Gap Low Seed Order EndBuf I Q Body Call.
set(en:=YaZ a(n2w op)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf SF W)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl a ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yh)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yi(YuI op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yar _ _ Table(Yi(YuI op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(band_state_frame head z(set_locals(locals a)z)bs tx msg fence first region tab log buf eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(band_state_frame head u out bs tx msg fence first region tab log buf End _).
exact(Y4X head entry u bs tx msg fence first region tab log buf Seed Order EndBuf Dom Byte Keys(fun addr H0=>Words addr ltac:(lia)) (band_state_frame head z entry bs tx msg fence first region tab log buf eq_refl Qz)).
Qed.
End Qc9w.
Module Qc9x.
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
Import QGo Qjp QbSX QKS Qwc Q9Q Qbgk Qbgf Qqz QDN QbNG Qc7j QbgY Qc7l Qar QT QU Qan Qr8 QaD QlU QQ Qa6 Qab Qai Q2M QfZ QJ Qb8 Qac Qaa QN Qas QG Qaz QbNT Qbv QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Import Qc9m Qc9o Qc9n Qc9J Qc31.
Theorem Yhf2 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygz c bs addr ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YfO head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf c ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YZ2 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(band_state_frame head c t bs tx msg fence first region outer log buf Frame Live).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Ygnw head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YhU c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Yheq head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region(path_mapped _ _ _ _ M AtMark)After(YhU c mark bs addr Entry Key)Gk Rk K Write Init Gap Bound(band_state_frame head c mark bs tx msg fence first region outer log buf Entry Live))as Updated.
refine(band_state_frame head done_ t bs tx msg fence first region outer log buf Exit _).
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhU c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycq,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YEn _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(Yhep input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (NOrder nib Nib)_ Read Timed Init Gap EndBuf(band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+destruct Order;lia.
+apply(YF7 input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfyh before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End Qc9x.
Module Qc9y.
Import Qb9H Qcz QdD Qas Qb9G.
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
Import QGo Qjp Qc7m QhH QbZ8 Qc7z Qxl QKS Qwc Q9Q Qbgo Qbgp Qbgl Qqz QbNb QbTq QbTr QbTy QbUX QDN QbNG QiA Qar QY QT QU Qan Qr8 Qap QaD QdE QQ Qa6 Qab Qai Qao QJ Qb8 Qac Qaa QaR QN Qas SiteTracker QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qc9J Qc9P Qc9p Qc31 QZ Qc9x.
Theorem Yhf3 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yaw(YI9 pl)cache ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YfO head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->(G t/\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YgoJ head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ygo9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- exact(Yhf2 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb outer region D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
Qed.
Theorem Yhf4 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Ygz x bs target ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YfO head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->
(G t/\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMd h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgoJ head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoR read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YMc u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ygo9 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(YhU u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhe h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgoD input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YhU u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof(YhU x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJz x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
{ exact(Ygo1 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YhU z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YAL pl bs msg next ltac:(lia)ltac:(lia)LocZ)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
{
exact(Yhet input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb outer region D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YhU z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
Qed.
End Qc9y.
Module Qc9z.
Import Qb9H Qcz QdD.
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
Import Qjp QbMi Qhe QhH QbZ8 Qbjv QbMh QKS Qwc QbqP QbuJ QbqR Q9Q Qbgw Qbgp Qb6 Qqz Qbgy Qbh1 QbN6 QbNb QbTq QbTt QbUE QbTu QDN QbNG Qc7h QbuT Qc80 Qbuf Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 Qm5 QaD QaU QAK QdE QQ Qa6 Qab Qai Qao QJ Qb8 Qaa QaR QN Qaq Qas SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Import Qc9r Qc9y Qc9J Qc31 Qc9H QZ.
Theorem Yhf5 sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->
(Ycb h bs tx msg fence first target \/YcL bs target) ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Y7 h bs tx msg fence first sel ->Yaw sel cache ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf h ->G h ->R h items ->let Live:=fun u=>G u/\Yoo origin u bs tx msg/\Yot head u bs tab log buf/\YZ7 h u bs pl rows n bo arr tx log builder msg fence first in
Yoo origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->YN site(strlit "set_storage")args ->Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init LBuf EndBuf(Start&Old)Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_).
pose proof(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0&_&_&_&_&_&Hi0&_&TF0&FM0&MF0&FH0&_&_&_&_&_&_&_&Bounds).
assert(Range:forall ptr,Yhdm bs tab log buf ptr ->w2n bs<=w2n ptr/\w2n ptr+8<=w2n tx/\
(w2n ptr+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n ptr)).
{ intros ptr A0;destruct Init as(_&_&Bt&Tk).
destruct A0 as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt top0);lia);lia. }
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t).
2:{ destruct Done as(Gt&_&Bt&Pt);exact(conj(Pt(RM t Gt)_ Start)Bt). }
refine(YgKT h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(conj Old(fun _ _ RX=>RX))))Run Good Time).
- intros x y Mx Op(Gx&Ix&Mem&Pre).
pose proof(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:Yot head y bs tab log buf).
{ intros loc A0;destruct(Range loc A0)as(Lx&Hx&Side).
rewrite(proj2(proj2(proj2 Op))loc ltac:(lia));exact(Mem loc A0). }
refine(conj Gy(conj _(conj My(Ygoe h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre)))).
destruct Op as(_&Dm&B&W).
pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Y57 origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy)
(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx&Ix&Mem&Pre)En Body Bound.
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yz)in H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- exact(YfyM head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y57 origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top&_&_&_&H&_&Cap&_).
destruct Eff as[S|[W|W]].
- refine(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- refine(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YhEO x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
split.
{ intros loc A0;destruct(Range loc A0)as(Lx&Hx&Side);rewrite<-(Mem loc A0);destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yur ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;lia. }
refine(Ygod h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(Ygoh head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_&Rx).
destruct(proj2(YgoI head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YhEb origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML Order(RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
pose proof(Yha6 sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low Ge(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as Wp.
pose proof(Yhev head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v tab region ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low Ge(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body Init LBuf EndBuf(band_state_frame head x e bs tx msg fence first region tab log buf eq_refl(conj(Pre(RM x Gx)_ Start)Mem)))as BandWarm.
assert(Next:Yk6 x z bs tx msg fence first sel)by exact(Yim x e z bs tx msg fence first sel(Yon x e bs tx msg fence first sel eq_refl)Wp).
split.
{ exact(proj2 BandWarm). }
intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+destruct(YgoY input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
destruct(Yhf3 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound Init LBuf EndBuf(conj(Pre(RM x Gx)_ Start)Mem))as(_&NextBand).
destruct(YhEq origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz&_) &Keep). refine(conj Gz(conj(Keep Ix) (conj _ _))).
*exact(proj2 NextBand).
*intros _;exact(YeO h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Ygz x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(Ylf x bs tx msg fence first target(Yca h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Ygtm x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(Yhaa sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_&Next).
destruct(Yhf4 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Init LBuf EndBuf(conj(Pre(RM x Gx)_ Start)Mem))as(_&NextBand).
destruct(YhEr origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz&_) &Iz).
refine(conj Gz(conj Iz(conj _ _))).
*exact(proj2 NextBand).
*intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix(conj Mem Pre)))En Body Bound).
Qed.
End Qc9z.
Module QcA0.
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
Import QaA QKS Qb6 QZl QT QU Qan Qaj QOL QQ QbS Qs4 Qn5 QWq Qab Qai QJ QiI QnS Qaa QNq QaI QaR QNe QN Qaq QG QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qc9O Qc9N Qc9I Qc9K Qc9J Qc31 Qc9H Qaz QgF QZ.
Theorem optional_band input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first head region outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,((account_key_phase true s tx key/\YeW s bs key) \/
(Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key)) ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->YfO head bs outer ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM Init Gap L B0(RX&Old).
set(X:=band_owns region bs buf)in*.
pose proof(YyJ head s bs outer log buf Init Old)as Seed.
assert(G:w2n(YE bs)+64<=w2n tx)by lia.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5z en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(W0:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\YfO u bs outer)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5z en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yhe1 en last bs outer tx msg fence first hp O Ro H G Keep Fz). }
assert(Result:Y7 t bs tx msg fence first O/\YfO t bs outer/\frozen O bs s t).
{ destruct Kind as[(Kp&Kb)|(Kp&Kb)].
- destruct(tri_optional_account_tables(Yi guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(_&Own&Keep).
exact(conj Own(conj(proj2(proj2(Yhe3 _ s s t outer key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables Seed BsR TxR MsgR Kp Kb Ka W0 Run)))Keep)).
- refine(proj2(Yhe8 outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR s
_ s s t key ret Ms(reached_root _ _)RM Kp Kb Ka Run _(conj Tables(conj Seed(fun a _=>eq_refl))))).
intros x y v Hit R Read(T&A&Y).
destruct(W0 x y v Hit(conj R(conj T A))Read)as(Ry&Ty&Ay).
exact(conj Ry(conj Ty(conj Ay(proj2(proj2(W x y v Hit(conj R(conj T Y))Read)))))). }
destruct Result as(Own& (_&Final&_) &Fz).
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
refine(YHo head s t bs outer log buf Old _).
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yc6(YE bs)(YCG buf)).
split;[right;right;auto|unfold YB,Yc6;rewrite Yhdo by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YB;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QcA0.
Module QcA1.
Import Qcz QdD.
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
Import Qhe Qbgu QbTm QbMh Qc7v QKS Qwc Qb6 Qqz QbTa QDN QbTJ Qar QT QU Qan Qr8 QaD QQ QbS Qs4 Qn5 Q5I Qab Qai QJ QeI Qac Qaa QN QG QEg QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Import Qc9J QcA0 Qc31 Qaz.
Theorem Yhf6 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->account_key_phase true s tx target ->YeW s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\band_state head bs tx msg fence first region tab log buf en/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgJo input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head region tab buf
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(or_introl(conj(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)))Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Init Gap LBuf EndBuf(band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJV head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem Yhf7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ycb s bs tx msg fence first target ->YbZ s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\band_state head bs tx msg fence first region tab log buf en/\Yb8 s en bs tx msg fence first/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target Pre Created)
(YdO s account bs tx Entry Ix))as(Phase&Block).
destruct(YgoS input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head region tab buf
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(or_intror(conj Phase Block))Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Init Gap LBuf EndBuf(band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Saved:Yk6 s after bs tx msg fence first(fun _ _=>False)).
{ apply(Yim s account after bs tx msg fence first(fun _ _=>False) (Yon s account bs tx msg fence first(fun _ _=>False)Entry)).
exact(YhaR(fun _ _=>False)input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase
Block Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJV head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
split;[exact(YeO s after x bs tx msg fence first(fun X R0=>proj1(Saved X R0)) (Ya4 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End QcA1.
Module QcA2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA QbTS Qbji Qbgr QbTf QbTe QbTa QU QLu QMU Qr8 QaD Qax0 QQ Qb9 QaI QaR QN Qaq Qas QEg Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qm3 QNT Qc31 Qc9H Qaz QZ.
Import ListNotations.
 
Theorem Yhf8 {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count target ret tab buf:mapped s ->YFS s tx floor log kb address lo items hp outer registry count ->YfO s bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=lo ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->Yot s t bs tab log buf.
Proof.
intros M(Count&_&Id&Live&Targets&Ptr&Keys&Inner&Floor&Cover&Choice)
(_&_&Bt&Tk)Low Gap After EndBuf Lower Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
assert(OH:w2n(Yx outer)<=w2n hp).
{ pose proof(YP4 s hp outer(Yx outer)88(proj1 Ro) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+YJ):word 64)).
assert(Post:w2n post=w2n log+YJ)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun(b:word 64)len=>(b=log/\len=YJ) \/(b=bs/\len=w2n log-w2n bs) \/ (b=post/\len=w2n buf-w2n post)).
assert(Size:24<=YJ)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,Ybd s hp r ->w2n tx<=w2n(Yx r) ->Yc1 s hp X[r]).
{ intros r R Above;split.
- intros q[<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(Yt4 s hp r c n R Seg).
unfold YV;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(Keep:forall b len a,X b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a).
{ destruct Choice as[Miss|(r&I&W&Pair)].
- assert(Q:YzJ s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(YgtJ s t hp log outer target kb ret X[]M H Base Al Fit J Cap Ro Q Table Addr(Group outer(proj1 Ro)ltac:(lia))ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))K Miss Run)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Save&_);exact Save.
- destruct(Each r I)as(Tr&Earlier&_).
pose proof(Floor(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as Hi.
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
destruct(YgJG s t hp log r kb ret X[]M H Fit J Cap Tr Q Pair K(Group r(proj1 Tr)ltac:(lia))ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)as(_&_&_&_&_&_&_&_&_&Save&_);exact Save. }
intros a[Inside|[-> | -> ]].
- apply(Keep post(w2n buf-w2n post));[right;right;auto|unfold YV;lia|unfold YB;lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YV;lia|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YV;lia|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcA2.
Module QcA3.
Import Qcz QdD.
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
Import Qhe Qbju Qc7w Qwc Qc7x QbZf Qar QT QU Qan Qr8 Qm5 QaD QQ Qs4 Qn5 Qai QJ QeI QaR QN Qaq Qas QG QaQ QaW QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QcA1 QcA2 Qc9J Qc9K Qc31 Qc9H Qaz.
Theorem Yhf9 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->YcL bs target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf y ->Yot head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
assert(Keys:account_key_phase true y tx target/\YeW y bs target).
{ destruct Position as[Early|Hi].
- exact(YgVw y bs pl rows n bo arr tx log builder msg fence first target(Yqh y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(Yhf6 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound Init Gap ltac:(lia)EndBuf Live)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(Ygtj head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
pose proof Save as(RX&Words).
pose proof RX as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(YHo head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal(@memory _ _)Frame:memory z=memory fin).
exact(Yhf8 en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected(YyJ head en bs tab log buf Init Words)Lo Gap Room EndBuf ltac:(lia)Older A K T(fun _=>Query)Update a0 W).
Qed.
Theorem YhfA input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->Ycb y bs tx msg fence first target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf y ->Yot head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
destruct(Yhf7 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound Init Gap ltac:(lia)EndBuf Live)as(en&fin&hp&outer&registry&count&_&Save&Keep&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgVr en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Yca y en bs tx msg fence first target Keep Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
pose proof Save as(RX&Words).
pose proof RX as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(YHo head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal(@memory _ _)Frame:memory z=memory fin).
exact(Yhf8 en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected(YyJ head en bs tab log buf Init Words)Lo Gap Room EndBuf ltac:(lia)Older A K T(fun _=>(or_intror(or_introl(or_intror Query))))Update a0 W).
Qed.
End QcA3.
Module QcA4.
Import Qcz QdD.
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
Import Qjp Qhe Qbuh Qbgu Qbgz QhH Qbud QbZ8 Qbjv QbMh Qwc QbqR Q9Q Qb6 Qqz QbhC Qc7y QbNb QbZN QbUa QDN QbNG Qc81 Qty QiA Qar QY QT Qan Qr8 Qap Qm5 QaD QaU QdE QQ Qa6 Qab Qai QJ Qb8 QeI Qaa QaI QaR QN Qaq Qas SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Import Qc9z QcA3 Qc9J Qc31 Qc9H.
Theorem YhfB sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->
(Ycb h bs tx msg fence first target \/YcL bs target) ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Yf9 h tx ->Y7 h bs tx msg fence first sel ->Yaw sel cache ->lo<=w2n stop ->YfO head bs tab ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf h ->G h ->R h items ->Yoo origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Packet Init Room EndBuf Initial Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(Yhf5 sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init ltac:(lia)EndBuf Initial Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx&Pins&Mem&Pre)En Body Bound.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(Ygof input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_&Rows&_) &_);exact Rows.
- destruct(Ygtn input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_&Rows&_);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDf y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdO x y bs tx eq_refl Ix)as Iy.
assert(Result:G z/\Yoo origin z bs tx msg/\
(Yao z bs pl rows n bo arr tx log builder msg fence first ->Yb8 y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(YgoU input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YhEu origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)
(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YhEo origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz(Ygp4 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz&Iz&Post).
refine(conj Gz(conj Iz(conj _ _))).
{ pose proof(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl(conj(Pre(RM x Gx)_(proj1 Initial))Mem))as Y.
destruct Position as[Position|Pos].
- exact(YhfA input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y).
- exact(Yhf9 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos
Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y). }
intro Rt;refine(YeO h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(YeO x y z bs tx msg fence first(Ya4 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End QcA4.
Module QcA5.
Import QlU.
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
Import QGo Qjp QIx Qhe QbXO QhH QB3 Qxl Qwc QbqR Qb8V Q9Q Qee Qb6 Qqz QbNb QDN QbNG Qc82 Qty Qar QY QT Qag QUe Qfa QRq QayV QayU Qan Qr8 QaJ QZ Qap Qwo Qm5 QaD QgB Qaww QdE QQ Qab Qai Qaf Qc2 QJ QaV Qb8 Qah Qaa Q8D QaR QN Qaq Qas SiteTracker QG Qaz Qbv QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Import Qfo Qc9w Qc9J QcA4 Qc31 Qb6.
Theorem YhfC ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YdR s bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first s ev ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->Yf9 s tx ->w2n msg+176<=lo ->YJ9 s bs tx msg ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yba start ws ->w2n pl+64<=w2n ws ->Ycf s ws bs ->Yks pl bs msg cache ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->lo<=w2n stop ->YfO head bs tab ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib HeadPath Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Packet Seed Room EndBuf Initial Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))as(cm&target&Ptr&Cell&Safe&Account).
destruct HeadPath as(phead&AtHead).
pose proof(Ykk input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(YcE s ev rec(proj1 Live))as Lrec.
set(sel:=fun(_:word 64) (_:N)=>False).
assert(Own:Y7 s bs tx msg fence first sel).
{ exact(Yej s bs tx msg fence first sel _(proj1 Initial) (fun _ _ H0=>False_rect _ H0)). }
refine(Yhf1 85(or_introl eq_refl)main sys s t ev rec head bs tx msg fence first region tab log buf(proj1(proj1 Live))Path Fetch Ms Fr Gap Lrec Seed(proj2 Order)EndBuf _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Hm:Yf9 h tx)by(exact(proj2(Ygw s h tx msg Eq)Marks)).
assert(Mode:Ycb h bs tx msg fence first target \/Qm5.YcL bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yca s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Created). }
exact(YhfB sel s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r tab region D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell(YhU s h bs target Eq Account)Ch Sep Mode PW(Yoi s h ws bs Eq Placed)Location Hm(Ya4 s h bs tx msg fence first Eq sel Own)ltac:(intros ? ? ? ? H0;contradiction)Packet Seed Room EndBuf(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)
(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End).
Qed.
End QcA5.
Module QcA6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjh BBCopy QbZ8 QB3 Qoc Q8O Qbb5 Qbd3 QbbA QbgU Qbai Qq8 QbZo Qbge QbZp QbZt Qyq QbXP Qty Qar QT Qav QUe Qan Qcx QaJ QZ QaF Qaj QaD QoT QQ QmA Qbk Qai QJ QN QG Qaz Qea QdX.
Import QbbE Q8Y Q9Q Qbgi Qbgm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import BBCopy Qbcy QkL QbVT QcI QIx Q1Z QCV Qbk5 Qbkb Qb83 QbVs QfM Qbhs Q6P QbbE QfP QB3 QbRF Qoc QbXw QbVh QbhZ Qbhf Q8Y QbjR Qbhy Qbfq QbiC Qbi0 Qbi9 Qbd3 Qbi4 QbgO QbbA Qbi2 QbgM Qbaa QbgS Qyq QbVo QblU QblW Qdb Qar QY QT Qav QUe Qd2 Qgq Qj2 Qes Qan Qcx QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qgv Qqv QQ Qbk Qs5 Qab Qai QJ Qac Qaa QN QG Qaz Qea.
Import Qqz Qc9u Qc9J Qc31 Qc9Z Qwc QaM QcA5 QbQE.
Theorem YhfD input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n(YE bs)+64<=w2n log ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YfO head bs tab ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low Older Above Len After Key Kpl PL Layout(((B&Xs) &Chain) &_)Joint Fetch Call Saved.
pose proof(YQ3 s bs pl rows n bo arr tx log builder msg fence first Joint)as ReadFacts.
destruct Joint as(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae guestAst _ s0 D)as Base.
assert(Align:YhG s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
intros Seed Room EndBuf Initial.
exact(YhfC ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb tab region
D M Base Root Site Time U P Sponge Nib HeadPath Kpl PL Fr Gap Align L(proj1 Ix) (proj1 Saved ev Ev)G KeyGap After O BA Low Older(proj1(proj2 Saved))Above ReadFacts Key Work PW Placed Location Prefix Sep Rows Len Seed Room EndBuf Initial Fetch Call).
Qed.
Import ListNotations.
Theorem YhfE input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->FLOOKUP(globals x)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YeA bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YkE x ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->YheS[85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YheS[84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Older Above Len Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=85))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaE _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhfD input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab
D(proj1(YqM x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Nib HeadPath KeyGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G)O BA Low Older Above Len After Key Kpl PL(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Ynu bs tx msg fence first x en Eq Read)Seed LogBuf EndBuf Ia).
Qed.
End QcA6.
Module QcA7.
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
Import Qjt Qbk5 QbXn Qblo Qar QY QT QU Qcx QZ QaD QQ QbO Qab Qbl Qao QJ Qb9 Ql9 QN Qaq Qas SiteTracker QbmJ Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Import Qby QSw Qaz Qc9c QaI QaA QZ Qc9J Qc9I Qc31 QbW3 Qfo QbXl QmA Q2P QaR.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Ynj o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YhfF head region tab(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n bs ->Yby x msg ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros M B At Here En Run Low(Ord&_) (_&_&Bt&Tk)Gap EndBuf(Own&Old).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_).
set(X:=band_owns region bs buf).
set(O:=fun ptr size=>X ptr size \/YS bs pl rows n bo arr tx log builder fence first ptr size).
assert(RO:Y7 y bs tx msg fence first O).
{ exact(YqH y bs tx msg fence first X _(Yhg x y bs tx msg fence first X eq_refl Own)RM). }
split.
- refine(Yej z bs tx msg fence first X O _(fun ptr size I=>or_introl I)).
refine(YgNm y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)_ _ _ RO).
+right;left;left;left;split;reflexivity.
+right;left;right;split;reflexivity.
+right;right;split;reflexivity.
- assert(Above:w2n tx<=w2n(Yx a)).
{ rewrite TA,(proj1 Links);change(w2n msg+176<=w2n(Yaa(memory y)msg 152))in Ord;lia. }
pose proof(YheY y z hp a _ bs tx Mx Hp Lim Row Low ltac:(lia)ltac:(lia)Above(YgS3 y z ev a _ v Fr Mx Act S168 Key Run))as Keep.
intros ptr W;rewrite Keep;[exact(Old ptr W)| |].
all:destruct W as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Warm.
End QcA7.
Module QcA8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qjt QbMX Qhe Qbk4 Qbk6 QbhM QbVB QfM QHV Qee Qb6 QbjO QbjP Qyq QiA Qar QT QU Qan Qaj QaD QgB QQ Qa6 Qab Qai Qao QJ Qac Qaa QN SiteTracker QG.
Import Qbk5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Import Qc9O Qc9N Qc9K Qc9J Qc31 Qc9H Qaz QaI Qgl.
Theorem YhfG input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yao x bs pl rows n bo arr tx log builder msg fence first ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YgpK input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
pose proof(Ycm x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)as RM.
destruct(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)as(Own&Pre).
pose proof(YyJ head y bs tab log buf Seed Pre)as Sy.
destruct Key as[Sep|New].
- assert(Mode:Yd6 y bs tx key).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(Yf5 y bs tx key(proj2(proj2 I))Mode)as(Kp&Kb).
destruct(Yhe6 input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound RM Sponge key Kp Kb A Own Sy Gap LBuf EndBuf)as(Rz&Post).
exact(conj Rz(YHo head y z bs tab log buf Pre Post)).
- destruct(Ylf y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya4 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx&Bl).
destruct(Yhe9 input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound RM Sponge key Tx Bl A Own Sy Gap LBuf EndBuf)as(Rz&Post).
exact(conj Rz(YHo head y z bs tab log buf Pre Post)).
Qed.
End QcA8.
Module QcA9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe Qjt Qbk4 Qbk6 QbXn QfM QbcL QbTk Qyq QiA Qar QT QU Qan QZ Qaj QaD QgB QQ QbO Qab Qai Qao QJ QaV Qaa QN SiteTracker QG Qad.
Import Qbk5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Import Qgl QcA0 Qc9J Qc9g Qc31 Qaz QgJ QaI.
Theorem YhfH input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yao en bs pl rows n bo arr tx log builder msg fence first ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(YaO _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yf5 x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
assert(Mid:C y).
{ exact(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(Ycm en x bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)Seed Gap LBuf EndBuf(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Live)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Yhee head y _ bs tx msg fence first region tab log buf Seed ltac:(lia)EndBuf _ Mid).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem YhfI input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=band_state head bs tx msg fence first region tab log buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yao x bs pl rows n bo arr tx log builder msg fence first ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B At Here En Run Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(YhfH input ctxt s0 k sys y z v lower bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w head region tab
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Seed Gap LBuf EndBuf(Ycm x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)
(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)Run).
Qed.
End QcA9.
Module QcAA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbNC Qjp QOZ QbN0 QY QT QbLh Qb09 QU Qax QdI Qr8 Qair QaD QQ Qa6 Qdu Qfb QdT Qaf Qao QacO QJ QbLf Qah QN QdC Qaz QbLm Qbv Qam QCI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Import Qab Qoy Qm3 QZ QaQ QiN QTW QaI Qbq Qb9 Qas QaW Qc31 Qc9H QNT QyJ Qaq QaA Qae.
Theorem YhfJ {F}(en caller:state 64 F)bs pl rows n bo arr tx log builder msg fence first root buf:mapped en ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfO en bs root ->88<=w2n bs ->w2n buf<=w2n tx ->reached clear_storage en YIr caller ->Yot en caller bs root log buf.
Proof.
intros Map(Ready&Reads&Floor&Linked)Order Key High After(_&_&Bt&Tk)Low EndBuf At.
set(P:=fun s=>Yot en s bs root log buf).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Old a A;rewrite(f_equal fst Data:memory t=memory s);exact(Old a A). }
assert(Seed:P en)by(intros a A;reflexivity).
assert(Range:forall a,Yhdm bs root log buf a ->w2n bs<=w2n a/\w2n a+8<=w2n tx/\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a)).
{ intros a[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YIr=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydci clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en YIr caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydq _(@YbV F 10)p Good s t r(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbV F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables&Indexes&Ordered&Links&_).
pose proof(Yel s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Y07 en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
pose proof(Yfud en s p xs(YE bs)ls rt(proj1 Map)Key Fit Visit Here Enter)as Arg.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first spec tab(proj1 Tz)Member Field)as(hp&row&H&Hi&Id&_&R&_).
pose proof(proj1(proj2(proj2 Tz))spec tab Member Field)as Above.
subst tab.
pose proof(YP4 z hp row(Yx row)88 R(or_introl(conj eq_refl eq_refl)))as Top.
set(X:=fun b len=>b=bs/\len=w2n tx-w2n bs).
assert(A:Yaw X row).
{ intros b len c n0[-> ->]Seg;pose proof(Yt4 z hp row c n0 R Seg).
unfold YV;lia. }
intros a B;destruct(Range a B)as(L&U&_).
refine(eq_trans _(Live a B)).
exact(Ykr z t hp row(YE bs) (n2w 1)ret R H Hi(path_mapped _ _ _ _ Map Entered)T Arg V Run bs(w2n tx-w2n bs)a
Low ltac:(lia)ltac:(lia) (proj1(Yfk X row)A _ _(conj eq_refl eq_refl))ltac:(unfold YB;lia)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yus z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym9 en z clear_storage Yus(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(Yjw z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intros a B;exact(eq_trans(Words a(proj2(proj2(Range a B))))(Live a B)).
Qed.
End QcAA.
Module QcAB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QD4 QbUp Qbji Qc31 Qc9H QT QNT QU QZ QaD QQ QJ QaI Qm3 QN Qaq Qas Qaz Qae Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Theorem YhfK {F}(s t:state 64 F)bs(tx:word 64)log hp target key ret tab buf:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->YaP s hp target ->Ya s(strlit "t")(Yx target) ->Ya s(strlit "key")key ->YfO s bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(Yx target) ->
((exists val,YzJ s hp target key/\Ya s(strlit "value")val/\
evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(exists root start n,mapped start/\reached root start(Yi guestFn_jdel)s/\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\
evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yot s t bs tab log buf.
Proof.
intros M H Fit J Cap Tr T K(_&_&Bt&Tk)Low Gap After EndBuf Upper Run.
assert(OH:w2n(Yx target)<=w2n hp).
{ pose proof(YP4 s hp target(Yx target)88(proj1 Tr) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+YJ):word 64)).
assert(Post:w2n post=w2n log+YJ)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun(b:word 64)len=>(b=log/\len=YJ) \/(b=bs/\len=w2n log-w2n bs) \/ (b=post/\len=w2n buf-w2n post)).
assert(Size:24<=YJ)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,Ybd s hp r ->w2n tx<=w2n(Yx r) ->Yc1 s hp X[r]).
{ intros r R Above;split.
- intros q[<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(Yt4 s hp r c n R Seg).
unfold YV;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(Keep:forall b len a,X b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a).
{ destruct Run as[(val&Q&V&Run)|(root&start&n&Ms&At&N&Run)].
- destruct(YguB s t hp log target key val ret X[]M H Fit J Cap Tr Q T K V(Group target(proj1 Tr)Upper)ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)as(_&_&_&_&_&_&_&_&_&Save&_);exact Save.
- destruct(YgLM root start s t hp log target key n ret X[]Ms At H Fit J Cap N Tr T K(Group target(proj1 Tr)Upper)ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)as(_&_&_&_&Save);exact Save. }
intros a[Inside|[-> | -> ]].
- apply(Keep post(w2n buf-w2n post));[right;right;auto|unfold YV;lia|unfold YB;lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YV;lia|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YV;lia|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcAB.
Module QcAC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QcAB Qhe Qc31 Qc9H Qee QY QT QFQ QFt QU Qr8 QaD QQ Qab QJ Qb9 QtF Qaa QN Qas QG Qaz QaQ Qea Qbq QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.
Theorem YhfL(start en s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->reached QG.entry_call start commit en ->Ya en(strlit "addr")key ->reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->Yb1 s tx ->Ycv bs tx msg fence first s key ->Rows s ->YfO s bs root ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Yot s t bs root log buf.
Proof.
intros Rows M Before Low After At Addr Site Run Fields Read R Seed Base Fit Above EndBuf.
destruct R as(prior& (rn&N&_&D&_& (hp&old&fresh&warm&Lay) &O&_) &_).
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&Ts&_&Bind&_&Gr&_).
destruct D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(YyK en s tx Code Site Ts)as(tab&arg&value&Dom&Slot&T&K&V).
pose proof(Yx8 en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
destruct(O hp rn H N 16(or_introl eq_refl))as(r&Sr&Tr&_).
assert(Ar:Yx r=tab)by(rewrite Slot in Sr;injection Sr;auto).
subst tab.
refine(YhfK s t bs tx log hp r key ret root buf(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Site))H Lim J Cap Tr T K Seed Base Fit Above EndBuf ltac:(lia)
(or_introl(ex_intro _ value(conj _(conj V Run))))).
destruct Read as[Sep|Created].
2:{ left;right;exact(YgVr s bs tx msg fence first key spec hp r Created Member eq_refl Slot H(proj1 Tr)). }
destruct(Ybn s tx tx_rows fresh spec Bind Member)as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(Ya8 s hp hp r actual(proj1 Tr)(proj1(proj1 Gr actual I)));pose proof(proj2 Field)as B;change(Yj s tx 16=Word(Yx actual))in B;rewrite Slot in B;now injection B).
subst actual;change(Yau r=20)in Bytes.
destruct Sep as[Small|High].
- left;right;pose proof Tr as((_&_&_&_&_&_&_&End&pos&_&_&_&Layout&_) &_).
assert(SmallKey:w2n key+Yau r+7<=w2n(Yx r))by lia.
exact(proj2(YdCt s(Yx r)hp _ _ _ pos _ key _ _ Layout End Al(or_introl SmallKey))).
- right;rewrite Bytes;exact High.
Qed.
Theorem YhfM(start s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:mapped start ->reached QG.entry_call start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")address ->Ya s(strlit "key")key ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YfO s bs root ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n address ->Yot s t bs root log buf.
Proof.
intros M At Run T K(prior& (rn&N&_&D&_) &_)Seed Base Fit Above EndBuf Floor.
destruct D as(hp&outer&registry&_&_&Id& (_&_&_&_&H&Lim&J&Cap& (Tr&_) &_) &_).
subst address.
exact(YhfK s t bs tx log hp outer key ret root buf(path_mapped _ _ _ _ M At)H Lim J Cap Tr T K Seed Base Fit Above EndBuf Floor(or_intror(ex_intro _ _(ex_intro _ _(ex_intro _ rn(conj M(conj At(conj N Run)))))))).
Qed.
End QcAC.
Module QcAD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe Q0x Qjp QbYg Qhe QJj Qbec Qee QDN QbNG QKp QY QT QFt QbLi QU Qr8 QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas QG Qaz Qbv QaQ Qae Qea QlH QaW QCI.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc9K QcAC Qc9H Qc31.
Theorem YhfN(start en t:S)floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca root buf:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Rows en ->Cache en ->
(forall u v value,reached commit en clear_storage u ->R u ->YbZ u bs tx ->Yb1 u tx ->
(forall spec,List.In spec tx_rows ->Yf1 u tx spec) ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->YfO u bs root ->Rows v/\Cache v/\Yot u v bs root log buf) ->mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->Ycv bs tx msg fence first en ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YfO en bs root ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Yot en t bs root log buf.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run Seed BsLow GapKey Above EndBuf.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
Ycv bs tx msg fence first st ca/\Rows st/\Cache st/\Yot en st bs root log buf).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Read&Ru&Cu&Bu);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(Yca u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(YuW u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YwG u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
split;[|intros q B;rewrite E;exact(Bu q B)].
refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Read&Ru&Cu&Bu).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YguH start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
pose proof(YhfL start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf ca
M Before Low After At Addr Visit Eval Ordered Read Ru(YyJ _ _ _ _ _ _ Seed Bu)BsLow GapKey Above EndBuf)as Bw.
pose proof(YHo _ _ _ _ _ _ _ Bu Bw)as Bv.
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->reached jset u(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yx8 en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(Yfuj en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv(conj Cv Bv))))))).
+destruct(Ygi4 en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(Yca u v _ _ _ _ _ _ Own Created))(conj Rv(conj Cv Bv))))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval(YyJ _ _ _ _ _ _ Seed Bu))as(Rv&Cv&Bw).
split;[|exact(conj Rv(conj Cv(YHo _ _ _ _ _ _ _ Bu Bw)))].
destruct Read as[Sep|Created];[now left|right].
refine(Yca u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgUZ u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0(conj C0(fun q _=>eq_refl)))))))))as(_&_&_&_&_&_&_&Result).
exact Result.
Qed.
End QcAD.
Module QcAE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbNC Qjp QbkG QbkH QbkI QbkJ QbkK QOZ Qee QbNG Qar QY QT QSL QbLh QU Qbj5 Qr8 QaD QQ Qa6 Qab QJ Qac Qah Qaa QN QdC QG Qaz QbLm Qbv QaQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import Qc9K QcAA Qc31 Qc9H QcAC.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yi guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
 
Theorem YhfO start u t ret L ws item kb root:mapped start ->reached QG.entry_call start clear_storage u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->YfO u bs root ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Yot u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run Seed Low Above EndBuf.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x/\Cache ws item kb x).
assert(Same:forall a b:S,Yy b=Yy a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra&Ca);split.
- refine(Yyr a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(YfyZ a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(Yfur u t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intros q B;now rewrite(f_equal fst Early:memory t=memory u).
- assert(Pre:P caller).
{ refine(Ygub u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(Ygua x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yy _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz&Cz).
pose proof Init as(Ready&Reads&Floor&Links).
destruct(YTK u caller YIr(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(R&Indexes&Ordered&Linked&Whole&Scratch&Message).
pose proof(Yel caller z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yj z tx 32=Yj u tx 32).
{ change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YXD u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)as(tab&addr&_&Slot&T&K).
rewrite<-Eq in Slot.
pose proof Rz as(prior& (rn&State) &_).
pose proof State as(_&_& (_&outer&_&_&_&Id& (_& (_&Field) &_) &_) &_).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
pose proof(YhfJ u caller bs pl rows n bo arr tx log builder msg fence first root buf
Map Init Order Key KeyGap After Seed Low EndBuf At)as Bc.
assert(Bz:Yot u z bs root log buf).
{ intros q B;rewrite(f_equal(@memory 64 _)Entry:memory z=memory caller);exact(Bc q B). }
pose proof(YhfM start z last value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L root buf addr
M Path Eval T K Rz(YyJ _ _ _ _ _ _ Seed Bz)Low KeyGap Above EndBuf ltac:(lia))as Bl.
intros q B;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
exact(eq_trans(Bl q B)(Bz q B)).
Qed.
Import QcAD QbkL.
Theorem YhfP start u t ret ca L ws item kb root:mapped start ->reached QG.entry_call start commit u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->Ya u(strlit "addr")ca ->Ycv bs tx msg fence first u ca ->evaluate(commit,u)=(Some(panSem.Return ret),t) ->YfO u bs root ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Yot u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read Run Seed Low Above EndBuf.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(YhfN start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca root buf
M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run Seed Low High Above EndBuf).
intros x y v Site R I F Links Installed Rx Cx Eval Sx.
destruct(Ygud bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval)as(Ry&Cy).
refine(conj Ry(conj Cy _)).
exact(YhfO start x y v L ws item kb root M(Yn _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval Sx Low Above EndBuf).
Qed.
End Loss.
End QcAE.
Module QcAF.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjp QbXY QbYb QbXV QbhP Qhe QbhR QbkL QbkM Qbk4 Qbf3 Qbk6 QSa QfM Qee QbXU QbYf QCu Qb6 Qyq Q7J QbkO QKp QEP Qar QT QCZ QU QcR Qan Qaj Qvc Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Qaf QJ Qb8 Qaa QN QdC QG Qaz Qbv Qam QCI QbLq Q1Y Qbk5.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import QaF Q6P Qae QY QcAE Qc9N Qc9O Qc9K Qc9J Qc9H Qc31 Qc9I QaR QgB Qjh QZ Qhe QbjP.
Theorem YhfQ input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient root region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,YF origin ev) ->YfO en bs root ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Y7 en bs tx msg fence first(band_owns region bs buf) ->Y7 fin bs tx msg fence first(band_owns region bs buf) /\
Yot en fin bs root log buf.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Good(ev&Ev)Seed0 BaseBs Above EndBuf Rt.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>Yot en x bs root log buf/\ Step x/\ R x/\ YLu en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qjp.YbG origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->Qb8.Yba start ws).
{ intros ws item Prefix;destruct Layout as(w&row&_&W&_&_&_&C&_).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin).
2:{ destruct Done as(Band&_&_&W);exact(conj(proj1(proj2 W _ Rt))Band). }
apply(Yguj en fin P value M(conj(fun q _=>eq_refl)(conj Initial(conj Live(YuW en en bs tx msg fence first eq_refl eq_refl eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Bx&Old&Tables&Word);split.
{ intros a A;rewrite(f_equal fst Same:memory y=memory x);exact(Bx a A). }
split.
{ apply(Y7P origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YDK en x y bs tx msg fence first Word(YuW x y bs tx msg fence first Same Domain Byte)).
- intros x(_&_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My(Bx&Old& (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ intros a A;destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
destruct Tables as(hp' &os&fs&wm&Ptr' &_&_&_&TF&FM&MF&FH&_).
unfold Yo in Ptr,Ptr';rewrite Ptr in Ptr';injection Ptr' as<-.
destruct Seed0 as(_&_&Bt&Tk).
rewrite Below;[exact(Bx a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+exact(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YDK en x y bs tx msg fence first Word(conj _(Yxy x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y5e x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgRK x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Bx&Old&Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb8 en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/Ycb z bs tx msg fence first key)).
{ destruct(YRG en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YLu z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(Y0x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgUQ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(YgUY input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YgpT input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ assert(Bz:Yot en z bs root log buf)by exact Bx.
pose proof(YyJ _ _ _ _ _ _ Seed0 Bz)as Sz.
pose proof(Oz _ Rt)as Rz.
pose proof(proj1 Tz)as RM.
pose proof(proj1(proj2 Tz))as Ix.
apply(YHo en z y bs root log buf Bz).
destruct Safe as[Sep|New].
- assert(Mode:Yd6 z bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj RM Ix)Small)|now left]. }
destruct(Yf5 z bs tx key Ix Mode)as(Kp&Kb).
exact(proj2(Yhe6 input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Kp Kb Addr Rz Sz High ltac:(lia)EndBuf)).
- destruct(Ylf z bs tx msg fence first key New Ix)as(Tx&Bl).
exact(proj2(Yhe9 input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time RM Sponge key Tx Bl Addr Rz Sz High ltac:(lia)EndBuf)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(Yguh input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YDK en x y bs tx msg fence first Word(YDK x z y bs tx msg fence first(YuW x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Bu&Old&Ready&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->YoB tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(YgpW en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
assert(Both:Yot u last bs root log buf/\Step last).
{ pose proof(Ym9 en u move(Yi guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\Ycv bs tx msg fence first u key).
{ destruct(YNd en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key&A&Read).
split.
{ destruct(Y7i origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)as(ws&item&L&Placed&Gap&Rest&Prefix).
destruct(Yla origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
destruct(Old ws item L Placed Gap Rest Prefix)as(Rows&Cache).
exact(YhfP bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb root
Map(Yn _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run(YyJ _ _ _ _ _ _ Seed0 Bu)BaseBs Above EndBuf). }
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct(Yla origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
split;[exact(YHo en u last bs root log buf Bu(proj1 Both))|split;[exact(proj2 Both)|]].
exact(conj New(YDK en u last bs tx msg fence first Word Upper)).
Qed.
End QcAF.
Module QcAG.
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
Import QEy Qjt Qbk4 Qbk6 QCd QOM QOi Qee Qb6 Qyq QbkP QiA QgK QeH Qar QT Qag QU Qav Qan QaJ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qab Qai Qc9 Qaf Qao Qts QJ Qac Qah Qaa QN QdC SiteTracker QG Qaz Qbv.
Import Qbk5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Import QcAF Qc9J Qc9K Qc9H Qc31 Q6P QaF.
Theorem YhfR input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient anchor region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists ev,YF origin ev) ->YfO anchor bs tab ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf en ->band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Packet Ev Seed Low Above EndBuf(Own&Bx).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(AboveKey:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(YhfQ input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient tab region
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0 Packet Ev(YyJ _ _ _ _ _ _ Seed Bx)Low Above EndBuf Own)as(Rt&Post).
exact(conj Rt(YHo _ _ _ _ _ _ _ Bx Post)).
Qed.
Theorem YhfS input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower anchor region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YfO anchor bs tab ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf x ->band_state anchor bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Good Seed Low Above EndBuf Band.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpP input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YhfR input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w anchor region tab
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Good(ex_intro _ ev(proj1(proj1(proj1(proj2(proj2 B))))))Seed Low Above EndBuf(band_state_frame anchor x y bs tx msg fence first region tab log buf eq_refl Band)).
Qed.
End QcAG.
Module QcAH.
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
Import Qjt Qc9J Qbk5 QDc QbYO QbkR QbkS QbWZ QbXf Q6P Qc31 Qc9H QbhV Qee Qb6 Qbhd Qyq QiA Qar QY QT Qag Qcc Qan QaJ QZ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YhfT input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Low EndBuf(R&_) (Rx&Old).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygun input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Rel.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Path.
pose proof(proj1(proj1 Good)ev Ev)as Res.
split.
- refine(Ygpu input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Path Fr Ex Packet Res Header _ Call _ R).
intros owns Rt;exact(Ya4 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
- apply(YHo head x z bs tab log buf Old).
intros q W.
destruct Seed as(_&_&BaseTab&Key).
assert(LowQ:w2n q+8<=w2n tx).
{ destruct W as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
destruct Rx as(hp&os&fs&wm&H&_&Max&_&T&F&G&Top&_).
refine(YZl input ctxt initial k y z ev hp v q D M0 Path Fr Ex H Max ltac:(lia)_ Call).
refine(Yguo s y ev rec l q Packet Fr Slot Header _ _).
+change(w2n hp<=scratchStart)in Max;lia.
+intros data cap Data Size Small Heap.
destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia.
Qed.
End QcAH.
Module QcAI.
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
Import Qc9I Qc9J QbXV QbYS Qbk3 QDc Qc31 Qc9H Qb6 QHf Qd0 Qcs QY QT Qa2 QDA Qcc QZ Qap QfQ QaF QAK QbCv QQ Qiw Qab Qbl Qao QJ QeN QWw QaI QN Qip SiteTracker Qaz QcY QhO Qae Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Open Scope N_scope.
Import ListNotations.
Theorem YhfU {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret head region root log buf:YfO head bs root ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yb8 s x bs tx msg fence first ->band_state head bs tx msg fence first region root log buf x ->mapped h ->YF h ev ->YH ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Ycu s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->band_state head bs tx msg fence first region root log buf t.
Proof.
intros Seed Lower EndBuf Pres(Rx&Old)M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YGa s x y tx msg Step(YMv x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&Ax).
assert(Py:Yo y cursor)by exact P.
destruct(YGG(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYQ y t _ My(ex_intro _ cursor(conj Py Ax))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof Rx as(h0&os&fs&wm&Ptr&_&_&Bt&Tf&Fm&Mf&Fh&_).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
assert(Frame:forall a,w2n a+8<=w2n tx \/YfQf x cursor bs tx msg(band_owns region bs buf)a ->memory t a=memory x a).
{ intros a A.
refine(Ygtx s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py _))_).
- destruct A as[L|Fz];[lia|exact(YfQg x cursor bs tx msg fence first _ Rx P a Fz)].
- intros data len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)data len Seg)as(O&Above).
destruct A as[LowA|(old&fresh&warm&L1&L2&L3&Gr&A)];[lia|].
destruct(YfIc x bs tx msg fence first owns data _(Pres owns Rt)O Above)as(h1&old' &fresh' &warm' &H1&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybd x cursor r)by(intros r InRow;exact(proj1(proj1 Gr r InRow))).
assert(E1:old=old').
{ apply(Y1l x x cursor h1 bs _ _ _ eq_refl L1 B1);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact InRow. }
assert(E2:fresh=fresh').
{ apply(Y1l x x cursor h1 tx _ _ _ eq_refl L2 B2);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact InRow. }
assert(E3:warm=warm').
{ apply(Y1l x x cursor h1 msg _ _ _ eq_refl L3 B3);intros r InRow;[apply Rl|apply Ready];apply in_or_app;right;exact InRow. }
subst old' fresh' warm'.
exact(Apart a A).
}
split.
- refine(Yeyd x t bs tx msg fence first cursor top _ Rx P Pt Al(conj More Cap)_ _ D Byte _).
+exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+intros o f w O F0 W G a A;apply Frame;right;exists o,f,w;auto.
- apply(YHo head x t bs root log buf Old).
intros a A;apply Frame;left.
destruct Seed as(_&_&BaseTab&Key).
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcAI.
Module QcAJ.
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
Import Qjt QcAI Qc9J QbYP Qbk5 QDc QbYO QbkR QbXf Qb83 Q6P Qc31 QbhZ QbhV QbhX Qee Qb6 Qbhd Qyq Qty QiA Qar QY QT Qag Qcc Qan QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa Qm3 QN QdC SiteTracker QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YhfV input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
YrE msg tx s ->Yf9 s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Lower EndBuf Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb8 s x bs tx msg fence first).
{ refine(YgU4 h x site args(fun u=>Yb8 s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yi0 u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygun input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJN input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygpu input ctxt initial k s y w ev rec bs tx msg fence first val D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Ygpi input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YhfU s h x z ev rec tail bs tx msg fence first hp site args body ls rt v head region tab log buf
Seed Lower EndBuf Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QcAJ.
Module QcAK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qbk4 Qbk7 Qbk8 Qbk6 Qbk9 Qee Qyq Qar QT Qfa Qan QaJ Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac QN SiteTracker QG.
Import QbkQ Qty Qb83 Qbk5 QbkX Q6P Qbka.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Import QaV QcA7 QcA8 QcA9 QcAG QcAH QcAJ Qc9w Qc9J Qc9g QbXn QDc Qc31 Qaz QmA Qb5 QhF QaF QaI.
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem YhfW input ctxt s0 k sys t lower root stack ev rec tail l a b head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YrE msg tx s ->Yf9 s tx ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->YfO head bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->let C:=band_state head bs tx msg fence first region tab log buf in C s ->C t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Seed Low High Above EndBuf C Initial.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
refine(Yhf1 255(or_intror(or_introl eq_refl))main sys s t ev rec head bs tx msg fence first region tab log buf(proj1 St)Site Fetch Ms Fr Gap(YcE s ev rec St)Seed(proj2 Order)EndBuf _ Run).
intros h y r Hit Eq Eval Good.
change(reached main sys opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1 St))).
enough(Done:Step y/\C y)by exact(proj2 Done).
refine(YgRZ h y ev(fun u=>Step u/\C u)r lower(path_mapped _ _ _ _ M Hit)Ev Fr _ _ _ Eval Good End).
- intros x z Mx Move(Old&Bx);split.
+exact(Y7P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+exact(Yhee head x z bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Move Bx).
- intros site f args x body ls rt v z Name At Here(Old&Bx)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y7y start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
split.
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygu6 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygu4 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygu5 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Ygum input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yguu input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygux input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
}
assert(RM:Yao x bs pl rows n bo arr tx log builder msg fence first).
{ destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1 St)))as(ws&item&items&Placed&Gap0&Rows&Prefix).
destruct(Old ws item items Placed Gap0 Rows Prefix)as((_& (_&_&_&_&_&R&_) &_) &_);exact R. }
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+destruct(destruct_warm_site h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh Bh At Here)as(Bal&_).
assert(W:Yby x msg).
{ destruct(proj1(proj2(proj2 B)))as(_&_& (p&A&B0&_) &L1&L2).
destruct(proj1(proj2(proj2 Bal)))as(_&_& (q&A' &B' &_) &L1' &L2').
unfold Yby;rewrite<-L1',<-L2',<-A',<-B',A,B0,L1,L2;exact(proj1 Orders). }
exact(YhfF s bs pl rows n bo arr tx log buf msg fence first Before After head region tab h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call Low W Seed High EndBuf Bx).
+exact(YhfI input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia)EndBuf RM Mh Bh At Here En Call Bx).
+exact(YhfG input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia)EndBuf RM Mh Bh Eq Loc Order At Here En Call Bound Bx).
+exact(YhfS input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old Packet Seed Low Above EndBuf Bx).
+exact(YhfT input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed(proj2 Order)EndBuf Initial Bx).
+exact(YhfV input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Seed(proj2 Order)EndBuf Bx).
- split;[|exact(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Sites.
End QcAK.
Module QcAL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbcy QkL QbVT QcI QIx Q1Z QCV Qbk5 Qbkb Qb83 QbVs QfM Qbhs Q6P QbbE QfP QB3 QbRF Qoc QbXw QbVh QbhZ Qbhf Q8Y QbjR Qbhy Qbfq QbiC Qbi0 Qbi9 Qbd3 Qbi4 QbgO QbbA Qbi2 QbgM Qbaa QbgS Qyq QbVo QblU QblW Qdb Qar QY QT Qav QUe Qd2 Qgq Qj2 Qes Qan Qcx QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qgv Qqv QQ Qbk Qs5 Qab Qai QJ Qac Qaa QN QG Qaz Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QaM QcAK Qc9J Qc31 Qc9Z.
Import ListNotations.
Theorem YhfX input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YrE msg tx s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YfO head bs tab ->88<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved Seed Low High Above EndBuf Initial.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc&Marks&_).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
exact(YhfW s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak head region tab D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call Seed Low High Above EndBuf Initial).
Qed.
Theorem YhfY input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YrE msg tx x ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->YeA bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->88<=w2n bs ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->YheS[255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YheS[85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Orders Good Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=255))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(YaE _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
exact(YhfX input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After(Y76 msg tx x en eq_refl Orders)
(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)
(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start x en Eq Le Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Ynu bs tx msg fence first x en Eq Read)Seed Low KeyGap LogBuf EndBuf Ia).
Qed.
End QcAL.
Module QcAM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Qc1G QTF Qc1E QbbE Q1z QRi QbxY QIy QbXy QbXx Qyq QbY4 Qar QT Qfa Qb0 Qan Qap QaF QbK QEr Q0E QaD QbG QaU Q8y Qbn Qk3 QaN QQ QbS QjI Qa6 Qab Qai Qcr Qpa QJ QaV Qac Qah Qk7 Qaa QN QG Qaz Qks Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import Qc9J Qc9g Qc9P Qc9H Qc31 QNO.
Lemma YhfZ {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->refund_path x y ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Path.
induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(Yhee head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Op).
- exact(Yhef stmt x y ev rec fuel r head bs tx msg fence first region tab log buf Seed Gap EndBuf Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Bt&_).
refine(Y4X head x y bs tx msg fence first region tab log buf Seed Gap EndBuf D Bt _ Low).
intros k I;apply Keys;cbn in I;repeat destruct I as[<-|I];try discriminate;contradiction.
- intro R;exact(J(IH R)).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yhfa head region tab input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
YfO head bs tab ->w2n buf<=w2n tx ->let W:=band_state head bs tx msg fence first region tab log buf in(forall pre rr,evaluate(YdM(Yi f0),h)=(rr,pre) ->YaX rr ->Live ev rec(ev+n2w 112)%w pre ->W pre) ->
(forall pre en mid,evaluate(YdM(Yi f0),h)=(None,pre) ->Yy pre=Yy en ->reached(Yi f0)h Ybo en ->Ymd en ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->W mid) ->W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Outer EndBuf W Write Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
pose proof(YhJu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdM(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->YrS pre t ev ->W t/\Ycl t).
{ intros pre((Watch&_) &_)L Tail.
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i YjD ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Yds in Eq;cbn[YjD List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YhfZ head pre t bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaO _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfSq op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(band_state_frame head mid t bs tx msg fence first region tab log buf(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgSb en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP(Write pre None Run I LiveP) (YgSh h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t/\Ycl t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfSr op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP(Write t _ Early eq_refl LiveP)(YYE t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya6 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywe input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(Write pre None Run I LiveP) (YgSn h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End QcAM.
Module QcAN.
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
Import QaA QcI QbkM Qc1E QfM Qb6 Qyq QEP Qar Qsq QaD QkZ Qmj Qd6 QmQ Qbh QN Qaq Qae Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import ListNotations.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc9J Qc9H Qc31 QZ Qaz.
Lemma Yhfb(start origin x z:S)region tab hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall ws item,YaC x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfO origin bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state origin bs tx msg fence first region tab log buf x ->band_state origin bs tx msg fence first region tab log buf z.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (_&_&Bt&Tk)High EndBuf(Rx&Old).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(Yla x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Yc3 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- refine(YZM x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay T Al Span Bs Ts D B0 _ _ Rx).
intros a A;apply Mem;[pose proof(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros a A;rewrite Mem;[exact(Old a A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAN.
Module QcAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qij Q0x Qbk5 Qbk6 QKS QbMY Qar QT Qag QU QbEY Qe5 QaJ Qf1 QaD QaU QbEV QQ Qbk QaE Qcr Qce QJ Qac Qah QoF Qil Qm3 QN Qat Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc9J Qc9P Qc31 Qaz.
Lemma Yhfc(s u:S)head region tab op bs tx log buf msg fence first:let Q:=band_state head bs tx msg fence first region tab log buf in
mapped s ->YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yi(YaA op))h ->Yl h=Yl s ->evaluate(Yi(YaA op),h)=(r,t) ->Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t)) ->Q u.
Proof.
intros Q M Seed Order EndBuf K Fetch Call Step.
destruct(YaL YI YA s)as(j&W).
pose proof(YiN _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaZ s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaZ s(n2w op))=Yh)by exact(proj1 M).
destruct(Yha s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa1 _ s _ z op rv C Cen Hop DL Run)|exact(YfZi _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(band_state_frame head t(set_locals(locals s)z)bs tx msg fence first region tab log buf Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached YA s(Yi(YaA op))h/\
Yl h=Yl s/\evaluate(Yi(YaA op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yfa2 _ s _ z op exn C Cen Hop DL Run)|exact(YfZj _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YQ _(YaZ s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(band_state_frame head t entry bs tx msg fence first region tab log buf Fin Layout)as InBand.
destruct(Yh7 t entry ev rec(f_equal(@Yy _)Fin)St)as(Ev&Cur&Empty&_).
destruct(YtI entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(band_state_frame head last u bs tx msg fence first region tab log buf End).
refine(Y4X head entry last bs tx msg fence first region tab log buf Seed Order EndBuf D B _ _ InBand).
+intros key I;apply Keys;exact I.
+intros q Bound;apply Words;lia.
Qed.
End QcAO.
Module QcAP.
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
Import Qbd8 Qbcu Qb83 QTF Qc1E QbmE QbT3 QfM QbcV Q5T QKS QbYH QbcX QbmG Qc1H Q8Y QbY7 QTS Qbe1 Qyq Qbd5 Qc1I QbmQ Qar QY QT Qb0 Qan QaJ Qbg QbV QaF Qf1 Qwo QaD QoT Qbn QQ QaK Qbk Qab QjN Qai QJ QaV Qac Qk7 Qaa QN QG Qaz Qae Qad Qc1Q.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbK Qau Qk3 Qa6 Qap QcAM QcAN QcAO Qc9J Qc31 Qbn Qks.
Theorem Yhfd anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->YfO anchor bs tab ->w2n buf<=w2n tx ->let I0:=band_state anchor bs tx msg fence first region tab log buf in(forall h pre r ev rec,reached main sys(Yi(YaA op))h ->Yl h=Yl s ->evaluate(YdM(Yi(YaA op)),h)=(r,pre) ->YaX r ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yak bs tx ->I0 pre) ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim)Seed EndBuf I0 PrefixProof.
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(Yhfc s t anchor region tab op bs tx log buf msg fence first
Ms Seed(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(Yhfa s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys lower h y(YaA op)r ev rec kb D Root(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))Seed EndBuf _ _).
{ intros pre rr Prefix Fl _.
exact(PrefixProof h pre rr ev rec(Yn _ _ _ _ _ _ Site Hit)Eq Prefix Fl Buf Arena Ms Fr Sep(proj1 X) (ex_intro _ aa(ex_intro _ ak L))Order). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held(value&Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygca input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgcX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgTW s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgTG s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(YaA op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Y8H s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Ywe input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yep pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:YoH en ev rec).
{ unfold YoH,Yj;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 X))))). }
pose proof(Ygdk en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaM en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yie pre en ev rec _(eq_sym(f_equal fst Data))
(Y6M s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgeO en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygyl en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yo en top)by(unfold Yo;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Yggm en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
refine(Yhfb start anchor pre mid region tab top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre Seed KeyGap EndBuf Held).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key Ikey;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key Ikey).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygz4 input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End QcAP.
Module QcAQ.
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
Import QaA Qb8q Qb8H Qbd QSn Qadd QcK QY QT QU Qsq Qp2 QQ Qb9 Qade Qoy QI9 Qb8E Qbh QaI QaR QN Qaq Qas QnQ QaQ QuY Qae Qa3 Qbq QaW Qcp.
Open Scope N_scope.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Local Opaque evaluate Yh guestAst.
Import QbN7 Qc31 QZ Qaz.
Theorem Yhfe {F}(s t:state 64 F)bs tx msg fence first r hp key value ret tab(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->warm_binding s msg r ->YaP s hp r ->Yo s hp ->YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YfO s bs tab ->Yj t tab 56=Yj s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Row H Q ArgD Key Val Run(Outer&_&Bt&Tk).
pose proof(Yc3 s hp h0 H Ptr)as E;subst h0.
destruct(YfyO s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybn s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya8 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Ykr s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
destruct(List.Forall2_app_inv_l _ _ Block)as(prefix&tail&Pre&Last&Eold).
destruct(Ybn s bs block_rows prefix(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq0& ((_&Qs) &_)).
change(Yj s bs 32=Word(Yx q))in Qs.
assert(Addr:Yx q=tab)by congruence.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq0;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yx r<>Yx q)by(intro Bad;exact(Yf2W(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
assert(Seg:YZ q tab 88)by(left;auto).
destruct(Ycw s hp _ _ _ _ Rep Base Str tab 88 Seg)as(Low&Size&End).
exact(Keep tab 88(tab+n2w 56)%w Low Size End(proj1(Yfk _ _)Peer tab 88 Seg)ltac:(unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia)).
Qed.
End QcAQ.
Module QcAR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QaB QkL QlS QGo QbXz QbYB QDN QbN9 QbN7 Qar QY QT Q2P Qpg QU QC1 Qfa Qcx Qap QaD QQ QgH QSw Qbl Qac QwR Qby Qadl Qbm QzI QaR QN Qas QnQ QaQ QcY QhO Qae Qcp Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import alignment.
Import ListNotations.
Import QKS QiI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qaq Qc9J Qc9K QcAQ Qc31 Qc9I Qc9H Qaz QgF QZ.
Lemma Yhff head region outer buf(s t:S)ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:YH ev ->mapped s ->YfV s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yw7 s(Yaa(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YfO head bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Fr M Setup RelKey Addr Run Seed Gap EndBuf(Rt&Old).
set(owns:=band_owns region bs buf)in*.
pose proof Setup as(_&_& (Ev&_) &_&r&b&Tables& (floor&Rows) & (A&B)).
destruct(YEA s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)as(hp&H&Al&Lim&Pa&Pb&Wa&Wb&Row&_).
assert(S168:Yj s ev 168=Word(Yx r))by(rewrite Pa;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx r))by(rewrite Pa,A;apply Ybp).
destruct RelKey as(start&Start&Rel).
rewrite<-Pa in Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&OrdEnd&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(Ft:Yl t=Yl fin)by exact(eq_trans EndFrame Inner).
pose proof(YhF s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(YfyR en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men(Yhg s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)as(Post&Keep&_).
split.
- exact(YdY t bs tx msg fence first O owns(fun b len I=>or_introl I)
(Yhg fin t bs tx msg fence first O Ft Post)).
- pose proof(YyJ head s bs outer log buf Seed Old)as Now.
assert(Se:YfO en bs outer)by exact Now.
pose proof(Yhfe en fin bs tx msg fence first r hp addr(n2w 1)rv outer O BsR TxR MsgR Men(Yhg s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall Se)as Root.
pose proof(Yhdo buf EndBuf)as Exact.
apply(YHo head s t bs outer log buf Old).
intros q A0;rewrite(f_equal memory Ft:memory t=memory fin).
destruct A0 as[Inside|[-> | -> ]].
+apply(Keep(YE bs)(Yc6(YE bs)(YCG buf)));[left;right;auto|].
unfold YB,Yc6;lia.
+apply(Keep bs 80 _ BsR);unfold YB;destruct Seed as(_&_&Bt&Tk).
rewrite Yq by(pose proof(w2n_lt log);lia);lia.
+exact Root.
Qed.
Import Q1z QIy Q37 QbmC Qyq QbVo Qar QT Qkh Qb0 Qan Qaj QaD Qyh QQ Qa6 Qfq Qab Qai Qao QJ QaV Qk7 Qaa QN QG Qaz Qam Qsi Qc1M Qc1N QKS QTS Qau Qk3 Qap QaU.
Lemma Yhfg head region outer(x z:state 64 HostMemory.HostMemory)ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:mapped x ->YH ev ->Y8 x ->Yaz x ev rec ->YjS x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YFh(set_locals ls(dec_clock x))ev ->YfO head bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf z.
Proof.
intros M Fr Ga Sx Root Enter Body Fl(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2y en z ex(proj1 M)Body). }
pose proof(YJT bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
intros Seed Gap EndBuf Old.
exact(Yhff head region outer buf en z ev rec addr rv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Fr M Setup Rel Arg Body Seed Gap EndBuf(band_state_frame head x en bs tx msg fence first region outer log buf eq_refl Old)).
Qed.
End QcAR.
Module QcAS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbXz QbY0 QTS QbmK Qyq Qo3 Qar QT Qh7 Qap QbK Qye QaD QaU Qgv Qsi Qk3 QQ Qi2 Qao QJ QN QG Qam Qau Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QKS Q55 Qbo Qxn Qaq QU Qb0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc9J Qc9H Qc31 QZ Qaz Qc1J.
Lemma Yhfh head region tab log buf(x t:S)bs tx msg fence first:YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->fresh_step x t ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros(_&_&Bt&Tk)Gap EndBuf(hp&stop&Frame&_) (Rx&Old).
split;[exact(Ytw x t _ _ _ _ _ _ hp stop Rx Frame)|].
destruct Rx as(q&_&_&_&H&_&_&_&TF&FM&MF&FH&_).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold Yo in H,P;rewrite P in H;injection H as<-.
intros a A;rewrite Keep;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yhfi head region tab log buf(start x t:S)ev rec site args p ls rt r bs tx msg fence first:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
intros(_&_&Bt&Tk)Order EndBuf(Rx&Old).
split.
- exact(proj1(YhQC(fun _ _=>False)start x t ev rec site args _ ls rt _ bs tx msg fence first Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl _ Rx)).
- destruct Rx as(hp&_&_&_&H&_&Hi&_&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
intros a A;rewrite Low;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAS.
Module QcAT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcAR QcAS Qc9J QcAM Qc31 Qaz Qc9g QCV Qbvr QbY1 QbbE QbW5 Q1z QbbY QRi Q7T QbcQ Q55 Qbcv QIy Q37 QbmH QNO QbXz QbY0 QTS QSP Qbvv Qyq QbVo QbYD Qar QY QT Qkh QYF QEB Qb0 Qap QbU QbK QaD Qgv Qbn QpP QdE Qk3 QQ Qfb Qfq Qab Qao QJ Qac Qah Qk7 QN QG QAs Qam QEs QbRO Qau Qa5 QKS Qc1G Qc1J Qc1O Qc1M.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yhfj head region tab start h pre f0 r ev rec:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yi f0)h ->Yl h=Yl s ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygdl bs pl rows n bo arr tx log buf msg fence first h f0 ev ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->let Layout:=band_state head bs tx msg fence first region tab log buf in Layout s ->
(forall site args x p ls rt v z,Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
Init Safe Price Outer BandGap B128 EndBuf Layout StartBand Lookup Seed.
assert(OrderBand:w2n(YE bs)+64<=w2n tx)by lia.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YhfZ head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yhd _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Yhfi head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymj in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(YdM(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygdn s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yid opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgTE opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgV opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgSi opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(Yhfg head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(Yqt s x z rec Rx(YRr x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdM(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y13 en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(Yhee head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(Yhfh head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqt s u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yqt s x y rec Rx Kp)(Pass(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yqt s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QcAT.
Module QcAU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QwN Qjt QbVG QbVB QDN Qar QT QU QbHP QbHQ Qan Qr8 Qaj QaD QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qaa QaI QN QG Qaz Qam Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qjt QbVH QbHR QT QU Qan Qr8 QZ QaD Qa6 QbO Qai Qce QJ QaV QN QG Qaz Qau Qad.
Import Qc9N Qc9a Qc9K Qc9J Qc31 Qc9H QO4 QPA QbXp Qyh.
Theorem Yhfk input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf ex ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YKg true ex en tx target eq_refl A)(YDY ex en bs target eq_refl B)). }
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Move:forall x y,Yl y=Yl x ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(Yhe6 input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr(proj1 Pre)(YyJ head en bs tab log buf Seed(proj2 Pre))Gap LogBuf EndBuf)as(New&Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)by exact(conj New(YHo head en z bs tab log buf(proj2 Pre)Frame)).
destruct(Y92 input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi9 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfR u1 tx(YE bs))by exact(Yi9 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfR en2 tx(YE bs))by exact(Yi9 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YheV en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf
RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf(Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.
Import Q1z QIy Q37 QbmC Qyq QbVo Qar QT Qkh Qb0 Qan Qaj QaD Qyh QQ Qa6 Qfq Qab Qai Qao QJ QaV Qk7 Qaa QN QG Qaz Qam Qsi.
Lemma Yhfl head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key Seed B1 B2 Old.
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(Yhfk input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After Seed B1 B2(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)RM C Idx Order Addr Mode Run).
Qed.
End QcAU.
Module QcAV.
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
Import Qbd8 Qbcu Qb83 QTF Qc1E QbmE QbT3 QfM QbcV Q5T QKS QbYH QbcX QbmG Qc1H Q8Y QbY7 QTS Qbe1 Qyq Qbd5 Qc1I QbmQ Qar QY QT Qb0 Qan QaJ Qbg QbV QaF Qf1 Qwo QaD QoT Qbn QQ QaK Qbk Qab QjN Qai QJ QaV Qac Qk7 Qaa QN QG Qaz Qae Qad Qc1Q.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbK Qau Qk3 Qa6 Qap QcAM QcAN QcAO Qc9J Qc31 Qbn Qks QcAP QcAT QcAU Q37 Q1z Qbcv QRi.
Theorem Yhfm anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->YfO anchor bs tab ->w2n buf<=w2n tx ->let I0:=band_state anchor bs tx msg fence first region tab log buf in
128<=w2n buf ->w2n log<=w2n buf ->I0 s ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read
Layout SP EndHeap Seed EndBuf I0 B128 LogBuf Initial.
refine(Yhfd anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP EndHeap Seed EndBuf _).
intros h pre result ev rec Hit Eq Run Flow Buf Arena Mx Fr Gap St Init Order.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(proj1 Joint)as Ix.
pose proof(conj Ix(conj(proj2 Orders)(proj1(proj2 Read))))as Tables.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(Ygdm s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h(YaA op)ev rec lower D Root Hit U P Time Floor Order Kind Eq Arena Fr St Init Ix)as Pricing.
refine(proj2(proj2(Yhfj s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab start h pre(YaA op)result ev rec Kind(Yn _ _ _ _ _ _ Root Hit)Eq Run Flow
Before After M Buf Arena Mx Fr Gap St Init Safe Pricing Seed KeyGap B128 EndBuf Initial _ Tables))).
intros site args x p ls rt v z StX Handles Here AtX Enter RunX Key. split.
- exact(YgaA input ctxt s0 k sys lower h(YaA op)site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Root Hit U P Time Floor Order Gap StX Handles Here AtX Enter RunX Key).
- exact(Yhfl anchor region tab buf input ctxt s0 k sys lower h(YaA op)site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Root Hit U P Time Floor Order Before KeyGap After Gap StX Handles Here AtX Enter RunX Key Seed LogBuf EndBuf).
Qed.
End QcAV.
Module QcAW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbcy QkL QbVT QcI QIx Q1Z QCV Qbk5 Qbkb Qb83 QbVs QfM Qbhs Q6P QbbE QfP QB3 QbRF Qoc QbXw QbVh QbhZ Qbhf Q8Y QbjR Qbhy Qbfq QbiC Qbi0 Qbi9 Qbd3 Qbi4 QbgO QbbA Qbi2 QbgM Qbaa QbgS Qyq QbVo QblU QblW Qdb Qar QY QT Qav QUe Qd2 Qgq Qj2 Qes Qan Qcx QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qgv Qqv QQ Qbk Qs5 Qab Qai QJ Qac Qaa QN QG Qaz Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QaM QcAK Qc9J Qc31 Qc9Z.
Import ListNotations.
Import Qbd8 Qbcu Qb83 QTF Qc1E QbmE QfM QbcV Q5T QKS QbYH QbcX QbmG Qc1H Q8Y QbY7 QTS Qbe1 Qyq Qbd5 Qc1I QbmQ Qar QY QT Qb0 Qan QaJ Qbg QbV QaF Qf1 Qwo QaD QoT Qbn QQ QaK Qbk Qab QjN Qai QJ QaV Qac Qk7 Qaa QN QG Qaz Qae Qad Qc1Q QcAV QbT3.
Import alignment.
Theorem Yhfn input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YrE msg tx x ->w2n YG<=w2n pl ->Yu5 start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->YeA bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->128<=w2n buf ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->YheS[244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YheS[255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding(stop&H&Al&Lim)Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(YaE _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(Yhfm head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path(Yn _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(Y76 msg tx x en eq_refl Orders)
(Ynu bs tx msg fence first x en Eq Read)
(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)SP(ex_intro _ stop(conj _(conj Al Lim)))Seed EndBuf Low ltac:(lia)Ia).
- destruct Funding as(cut&pre&A&B&C&L&E&Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
- change(Yo(Yl u)stop);rewrite<-End;exact H.
Qed.
End QcAW.
Module QcAX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEy Qey Qhe QPB Qb6 Qblo Qbme QKp QgK QeH QY QT Qag Qav QcR Qap Qbg QaT QaF Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QaU QQ QbS Qa6 Qab Qai Qbl Qc9 QdT QdG QzQ Qaf Qao Qts QJ Qb8 Qaa QN QdC QG Qaz Qbv Qar QbkP Qbk6 Qyq Qbk5 QcAF Q6P QaR Qc9I Qc9H Qc31 QcQ Qc9K.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
 
Theorem transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys prologue en ->storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybv en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->YfB origin bs pl rows n bo arr tx log buf address anchor fence first lo ->
(exists e,YF origin e) ->YfO en bs root ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Y7 en bs tx anchor fence first(band_owns region bs buf) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Yot en t bs root log buf.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(Yn _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Qey.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPB.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8j en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycg en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb8 en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Ycb en block tx anchor fence first key ->YcL block key \/Ycb m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yca en m _ _ _ _ _ _ Preserve K)]. }
assert(Mem:memory m=memory en)by exact(f_equal fst Same).
assert(Seed:YfO m block root)by(unfold YfO,Yd7 in*;unfold Yj in*;now rewrite Mem).
intros a InBand.
rewrite<- (f_equal(fun d=>d a)Mem:memory m a=memory en a).
refine(proj2(YhfQ input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient root region
D Sys(Yn _ _ _ _ _ _ ProSite Move)Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Logs Act Seed BaseBS AboveBuf EndBuf(Preserve _ Rt))a InBand).
apply(Y7P origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
Qed.
End QcAX.
Module QcAY.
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
Import QFa QCd QPy QI1 QNr Qb6 Qblo Qbmf QY QT Qap QaF Qaj QaU QQ Qab Qai QdG Qao QJ Qb8 Qac Qah QoD Qaa QN QdC QG Qks Qbmk Qyq Qbk5 Qar Q6P QaR Qc9I Qc9H Qc31 QcQ Qc9K QcAX QaD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ynj origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma Yhfo root region sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybo en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->Yy en=Yy pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybo en(Yi guestFn_frame_start)entry ->
(forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YYw pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yj entry child 112=panSem.Word cm ->reached(Yi guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->lower<=clock(snd(evaluate(prologue,p))) ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,YF origin e) ->YfO p bs root ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Y7 p bs tx msg fence first(band_owns region bs buf) ->forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Yot p t bs root log buf.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Logs Act Outer BaseBS AboveBuf EndBuf Rt.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YgkE pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YO0 pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
destruct Seed as(Tp&R&K&Links).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main(Yn _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A)
(YgW entry p _ _ _ _ _ recipient(Ya4 entry p _ _ _ _ _ E)C)Logs Act Outer BaseBS AboveBuf EndBuf Rt site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End QcAY.
Module QcAZ.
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
Import QbmW QbeH Qblo Qbk6.
Import QkZ QFa QbW0 QPy QeH QY QT Qag Qvc Qa7 Qm5 QQ QJ Qah QoD Qm3 QN QdC Qks Qae QaW Qab Qaj Qar QbeD QbeE Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbg QaF QI1 QbWX QbWZ QjA Qa2 Qxn Qzg Qbo QZ QbeF Qe0 Qw2 Q5J Qj8 QYG QkT QjW Qaf QcR QdT Qfb Qci Qbu QbeI QRP QgI Qcs Qco Qav QfX Qc9 QvJ Qad QbmU QxN QbeK Qbmh Qbk5 Qyq QcI QfM QaD QOK Qan QbeJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Context(a:word 64).
Hypothesis Range:w2n bs<=w2n a/\ w2n a+8<=w2n tx.
Local Abbreviation Step:=(fun x:S=>memory x a=memory pre a).
Local Abbreviation Both:=(fun x:S=>Ready x/\Step x).
Lemma Yhfp(Low:sourceBase<=w2n bs)input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->forall site args,YN site(strlit "run_precompile")args ->YcF prologue p(fun u=>Ready u/\Step u)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr site args Here x b ls rt r y At(Init&Old)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yhh)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
split.
- exact(YghK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x Yhh ls rt r y At Init Enter Run Flow).
- transitivity(memory x a);[|exact Old].
exact(YghJ input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim(proj1 Range)ltac:(lia)Run Flow).
Qed.
Lemma Yhfq input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->YgX x child floor ->Ready x ->Step x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Old Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
transitivity(memory x a);[|exact Old].
refine(YZl input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim ltac:(lia)_ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(LogSpan:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma Yhfr(x y:S):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(YghG pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- now rewrite(f_equal fst E:memory y=memory x).
Qed.
Lemma Yhfs input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->YgX p child floor ->
(forall w,w2n floor<w2n w ->YwM p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both t) ->
(forall site args,YN site(strlit "run_precompile")args ->YcF prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof YghF as Check.
refine(Yux prologue p Both Yhfr YGw _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3D f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgX x child floor).
{ apply(YtJ p x child floor Fr Fresh).
intros w Later.
refine(YW7 input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u args0 bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u args0 bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YO0 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
split.
+exact(YghC pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(Yhfq input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX(proj2 Prev)Body).
Qed.
End Prologue.
End QcAZ.
Module QcAa.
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
Import Qij QcI QFa QfM QbmV QbmX QI1 QbmY QbmZ QbfZ QNr QbfT Qbmg QbfS Qblo Qbli QY QT Qag QjA Qan QZ Qbg QaF Qaj QbG QQ Qab Qai QJ QaV Qb8 Qac Qah Qaa QN QdC QG Qks QNW Qbmi Qbmj Qbml Qbmm Qbmh Qyq Qbk5 Qbk6 Qar QaD Qae Qad QcAY QcAZ Qc1c QKS Qc9J QlO Qd2 Qap Q6P Qc9I Qc9H Qc31 Qc9K Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ynj origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma Yhft head region tab sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ybo en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybo,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YYw pre en bs tx msg fence first ->YgzZ en t rec ->memaddrs t=memaddrs en ->be t=be en ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,YF origin e) ->YfO head bs tab ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YE bs)+64<=w2n log ->band_state head bs tx msg fence first region tab log buf pre ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows Opened Dt Bt Logs Act Outer BaseBS AboveBuf EndBuf KeyGap(Rt&Old).
split.
{ exact(proj1(YhQg pre bs pl rows n bo arr tx log builder msg fence first(fun _ _=>False)input ctxt s0 k lower en t rec
D U P(Yn _ _ _ _ _ _ Sys Main)Data Dom Byte Time Low T J Rows Opened Dt Bt _ Rt)). }
destruct Opened as(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals).
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
pose proof(YyJ _ _ _ _ _ _ Outer Old)as SeedPre.
pose proof SeedPre as(_&_&Bt0&Tk).
pose proof(proj1 T)as(h0&_&_&_&_&_&Lim0&_&TF&FM&Top&FH&_).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0/\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:YeF child cr a0).
{ pose proof(proj2 Fr)as(Roof&_).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite(f_equal fst End:memory t=memory final).
transitivity(memory entry a0).
2:{ rewrite Older by lia;rewrite(f_equal fst Data:memory en=memory pre);exact(Old a0 Inside). }
refine(proj2(Y0D entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(YgkG pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YgzX origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(PriorMem:forall a,Yhdm bs tab log buf a ->memory p a=memory pre a).
{ intros a I;rewrite(f_equal memory E:memory p=memory entry),Older,(f_equal fst Data:memory en=memory pre);[reflexivity|].
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(Yhfo pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first tab region sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Logs Act(YyJ _ _ _ _ _ _ SeedPre PriorMem)BaseBS AboveBuf EndBuf(proj1(proj2 Seed)_ Rt))as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
transitivity(memory pre a0);[|symmetry;exact(PriorMem a0 Inside)].
refine(proj2(Yhfs pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed(PriorMem a0 Inside))Body Flow TimeP _(Yhfp pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit A Fr))).
- change(YgX(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0f input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
rewrite(Frame site x args body ls rt Seen Here Enter v y Call Good a0 Inside);exact(PriorMem a0 Inside).
Qed.
End Prologue.
End QcAa.
Module QcAb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Q3h Qc9N QcA9 Qc9K Qc9O Qc9J QCV Qhe Qc31 QHV Q1z QbbY QRi Qc9H QbfI QbfU Qee QPD QTS Qyq QEP Qar Qx7 QT QU Qkh Qan QZ Qap Qbp QaF Qf1 Qaj QaD QgB Qgv Qk3 QQ Qa6 QSw Qab Qai Qao QJ QaV Qac Qaa QN QG Qaz Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yhfu head region tab input ctxt s0 k sys h op ev rec a lower kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YF h ev ->Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb0(Yi f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla s ws bs item(proj1 Cx)Placed)as(Low&End).
intros Seed KeyGap LogBuf EndBuf Old.
destruct(band_state_frame head x(set_locals ls(dec_clock x))bs tx msg fence first region tab log buf eq_refl Old)as(Own0&Pre).
pose proof(YyJ _ _ _ _ _ _ Seed Pre)as Sy.
destruct Names as[->| ->].
- destruct(Ygk6 bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(YZQ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yd6 en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
destruct(Yhe6 input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr
Own0 Sy KeyGap LogBuf EndBuf)as(Rz&Post).
exact(conj Rz(YHo head en z bs tab log buf Pre Post)).
+assert(Held:Ycb en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(Yhg x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(Ylf en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Yhe9 input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr
Own0 Sy KeyGap LogBuf EndBuf)as(Rz&Post).
exact(conj Rz(YHo head en z bs tab log buf Pre Post)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YWz op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YhfH input ctxt s0 k sys en z val lower bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w head region tab
D Sys Path U P Time Floor Before After Seed KeyGap LogBuf EndBuf(proj1(proj1 Ix)) (proj1 Ix)Addr KeyArg(conj Own0 Pre)Run).
Qed.
End Loss.
End QcAb.
Module QcAc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc9g QcAS QcAR QcAU QcAb QcAM Qc9J QCV Qxo QbbE Qc31 QbW5 Q1z QbbY Q0H QbcY QRi Q7T QbcQ Q55 QbfV Qee QIy Q37 QNO QbXz QbY0 QTS QSP Qyq Qar Qx7 QY QT Qkh QYF QEB Qb0 Qan Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qgv Qbn QpP QdE Qk3 Qyh QQ Qa6 Qfb Qfq Qab Qai Qao QJ QaV Qac Qah Qaa QN QG Qaz QAs Qam QbRO Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma Yhfv head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb0(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->YfO head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intros Outer LogBuf EndBuf Old.
exact(Yhfk input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After Outer LogBuf EndBuf(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)RM C Idx Order Addr Mode Run).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yhfw head region tab input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->
(op=241 \/op=242) ->Yl h=Yl s ->evaluate(before_mark Yb0(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcB bs tx msg fence first s ev ->YfO head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\
band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand.
pose proof(proj2 Order)as OrderBand.
pose proof KeyGap as BandGap.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygcc s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
set(LayoutAt:=band_state head bs tx msg fence first region tab log buf).
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygk8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YhfZ head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgZb s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Yhfi head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymj in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb0(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
split.
+exact(proj1(Ygcd input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+intros Ry;exact(Yhfv head region tab buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first
D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key Outer LogBuf EndBuf Ry). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(Yqt s x z rec Rx W)|].
exact(Yhfu s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Outer KeyGap LogBuf EndBuf Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgTO op h x site args Op Mh Visit Here _).
destruct(wmark(YgV op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgTN op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(Yhfg head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key Outer BandGap B128 Lx0). }
2:{ exact(Yqt s x z rec Rx(YRr x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb0(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y13 en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(Yhee head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(Yhfh head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yqt s u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yqt s x y rec Rx Kp)(Pass(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yqt s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QcAc.
Module QcAd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcAc QcAM Qc9J QCV Qbdp Qbdr QTF QbbE Qc31 Q7E Q1z Qc0a QRi Qee QIy QbXy Qyq QbY4 Qar Qx7 QT Qfa Qb0 Qan Qap Qbp QaF Qf1 QbK Q0E QaD QaU Qbn Qk3 QaN QQ Qa6 Qai Qcr QJ QaV Qac Qah Qaa QN QG Qaz Qks Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yhfx head region tab input ctxt s0 k sys lower h t op r ev rec kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yi f0,h)=(r,t) ->Yaf r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
YfO head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->let W:=band_state head bs tx msg fence first region tab log buf in
W s ->
(forall pre u en mid val,evaluate(before_mark Yb0(Yi f0),h)=(None,pre) ->
(exists target,caller_path Yb0 target u(Yi f0)h) ->Yy pre=Yy u ->r=Some(panSem.Return val) ->reached(Yi f0)h Ybo en ->YF en ev ->Yy en=Yy u ->evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YEx u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Outer B128 LogBuf EndBuf W StartBand Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcE s ev rec St)as Lo.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb0(Yi f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(YhP6 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark Yb0(Yi f0),h)=(result,pre) ->YaX result ->W pre).
{ intros pre result Run Fl.
exact(proj2(proj2(Yhfw s bs pl rows n bo arr tx log buf address msg fence first lo
head region tab input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand))). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->YrS pre t ev ->W t/\Ycl t).
{ intros pre((Watch&_) &_)L Tail.
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i YjD ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Yds in Eq;cbn[YjD List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YhfZ head pre t bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Path L)|].
exists ev,rec;auto. }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygg2 h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L).
destruct(Reject t LiveP(Write t _ Early eq_refl)(YYE t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(YrS pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP(Write pre None Run I)Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yi f0)h Ybo en ->Y8 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaO _ _ _ _ A)as T.
destruct(evaluate(Ybo,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YggH f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(band_state_frame head mid t bs tx msg fence first region tab log buf Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L(Write pre None Run I))).
Qed.
End Loss.
End QcAd.
Module QcAe.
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
Import Qjp Qbd8 QoU Qby7 QbNb QhH Qb83 QTF Qby8 Q5T QgR QbdI Qxl QbdG Q1z QbbY Qc1S QRi QbdF QbfI QbfQ Q8Y Qbmo QbfU QbY7 QbNG Qbd5 Qty QEP Qb0 Qr8 QaJ QbV Qf1 Qwo QoT Qbn Qk3 QaK Qbk Qaz Qau Q6P Qbmn QbT3 QbmE Qij QcI QFa QfM QbmV QbmX QI1 QbmY QbmZ QbfZ QNr QbfT Qbmg QbfS Qblo Qbli QY QT Qag QjA Qan QZ Qbg QaF Qaj QbG QQ Qab Qai QJ QaV Qb8 Qac Qah Qaa QN QdC QG Qks QNW Qbmi Qbmj Qbml Qbmm Qbmh Qyq Qbk5 Qbk6 Qar QaD Qae Qad Qc1Y Qc1E QKS Qc1c QcAa QcAd Qc9J Qc31 QcAO Qc1X.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->YrE msg tx s ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->YfO anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf s ->band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP Outer BaseBS B128 AboveBuf EndBuf StartBand.
destruct(Ygyi start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(Yhfc s t anchor region tab op bs tx log buf msg fence first
Ms Outer(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):YjS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Yj4 bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Yhfx s bs pl rows n bo arr tx log buf address msg fence first lo
anchor region tab input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target Outer B128 ltac:(lia)EndBuf StartBand _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact E).
assert(Flow:YaX(@None(result 64)))by exact Logic.I.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygei s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygk7 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(Ygef s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(YaA op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Yged s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(Yga9 s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YgTe s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Y8H s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ AtEn))as Clock.
assert(Aen:Y8 en).
{ refine(Ywe input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yy en=Yy pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yep pre en ev rec Same Stack)as St.
pose proof(YSs _ _ _ _ Up(YOQ _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaM pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y6M s pre ev rec tail root stack Chain N Up))). }
pose proof LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y4d pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(YZQ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YAb en).
{ refine(Y3j _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YYv h pre u ev(YaA op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ygk3 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YYi h pre u en ev(YaA op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
pose proof(Ygzb pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(Yla pre ws bs item PreCache Placed)as(Bottom&Ceiling).
pose proof(Yqc pre en ws item PreCache Same De Be)as(hp1&_&_&_&BaseWs&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by lia.
refine(Yhft pre bs pl rows n bo arr tx log s buf address lo kb msg fence first anchor region tab sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP Layout _ Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt Good(ex_intro _ ev E)Outer BaseBS AboveBuf EndBuf KeyGap Held).
destruct(YhQS s bs pl rows n bo arr tx log buf address msg fence first lo(fun _ _=>False)input ctxt s0 k sys lower h pre op None ev rec kb D Root Hit U P Time Floor Order KeyGap Op H Exec Flow Before After Buf Arena Fr Sep(proj1 X)Layout Init Safe Seed Target)as(((_& ((Data1&_) &_)) &_) &_&_).
intros ws0 item0 L0 _ _ Rows0 Cache;exact(conj(proj1 Data1 L0 Rows0)(proj2 Data1 ws0 item0 kb Cache)).
Qed.
End QcAe.
Module QcAf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbcy QkL QbVT QcI QIx Q1Z QCV Qbk5 Qbkb Qb83 QbVs QfM Qbhs Q6P QbbE QfP QB3 QbRF Qoc QbXw QbVh QbhZ Qbhf Q8Y QbjR Qbhy Qbfq QbiC Qbi0 Qbi9 Qbd3 Qbi4 QbgO QbbA Qbi2 QbgM Qbaa QbgS Qyq QbVo QblU QblW Qdb Qar QY QT Qav QUe Qd2 Qgq Qj2 Qes Qan Qcx QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qgv Qqv QQ Qbk Qs5 Qab Qai QJ Qac Qaa QN QG Qaz Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QaM QcAK Qc9J Qc31 Qc9Z.
Import ListNotations.
Import Qbd8 Qbcu Qb83 QTF Qc1E QbmE QfM QbcV Q5T QKS QbYH QbcX QbmG Qc1H Q8Y QbY7 QTS Qbe1 Qyq Qbd5 Qc1I QbmQ Qar QY QT Qb0 Qan QaJ Qbg QbV QaF Qf1 Qwo QaD QoT Qbn QQ QaK Qbk Qab QjN Qai QJ QaV Qac Qk7 Qaa QN QG Qaz Qae Qad Qc1Q QcAV QbT3.
Import alignment.
Import QcAe QbVs Q6P.
Theorem Yhfy input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YrE msg tx x ->w2n YG<=w2n pl ->Yu5 start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfB x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->YeA bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->128<=w2n buf ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->YheS[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YheS[244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(YaE _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(paid_dispatch_band head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path(Yn _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(Y76 msg tx x en eq_refl Orders)
(Ynu bs tx msg fence first x en Eq Read)
(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut&pre&A&B&C&L&E&Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End QcAf.
Module QcAg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QCV QHs Qhe QHV Q1z QbbY QRi QbfJ QbfI Qee Qblt Qblo QbXz QTS Qyq Qar QY QT QU Qkh Qan Qap Qaj QaD QgB QYH QQ Qa6 QSw Qab Qai Qao QJ QaV Qb8 Qac Qaa QN QG Qam Qc1K Qc1U QKS Qc9J Qc31 QcAM Qaz Qc9O Qc9N Qc9K Qc9H.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem create_account_band head region tab ws input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work Outer KeyGap LogBuf EndBuf Prior.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgjS h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YZQ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaO _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Prior)as(Rg&Old).
pose proof(YyJ _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state en bs tx msg fence first region tab log buf z)by exact(conj(proj1 Held)(YHo _ _ _ _ _ _ _ Old(proj2 Held))).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yd6 en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Yhe6 input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+assert(Held:Ycb en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(Yhg x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(Ylf en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Yhe9 input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End QcAg.
Module QcAh.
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
Import QCV QbkM Qbca QSa Qxl QbW5 Q1z QRi QbcH QbcD QIy QTS Qyq Qar Qsq Qan Qap QbK QaD QQ QN Qau Qad Qbbt QKS Qaq Qae Qc9J Qc31 QcAM Qaz Qc9H QZ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YJ<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Local Abbreviation Has:=(fun x=>band_state head bs tx msg fence first region tab log buf x).
Theorem Yhfz h early second:YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n buf<=w2n tx ->mapped h ->Ygci s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y3Q(creation_cut early second)h(fun x=>
((YkD s x bs tx msg fence first ev rec watch/\
Has x/\Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\
Yj4 bs pl rows n bo arr tx log buf msg fence first x/\Ylw s x ev msg) /\
Yad x ev/\Y8 x) /\record_words s x rec).
Proof.
intros Seed KeyGap EndBuf M Steps;apply(Ygbw _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yab hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(Ygbl early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yc3 x hp q H Q)as ->;exact Bound. }
destruct(Ygch s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
pose proof(proj1(Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out(proj1 I)))as Res.
destruct Lx as(R&Old);split;[exact(Res _ R)|].
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(Yc3 x hp hp0 H Ptr)as Eq;subst hp0.
pose proof Seed as(_&_&G1&G2).
intros q Iq.
assert(Range:w2n bs<=w2n q/\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(lia)ltac:(lia));exact(Old q Iq).
Qed.
End Prefix.
End QcAh.
Module QcAi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcb QCV Qbch Qbmq Qbcg QHs QbwH Qbdj Qbca QfM Qxl QbW5 Q1z QRi QbcD QbfJ Qee QIy Q37 QbmH QNO QbXz QbY0 QTS QSP Qbvv Qyq QbVo QEP Qar QY QT Qag Qkh Qav Qd2 Qb0 Qan QaJ Qap QbK Qaj QaD Qgv QbEM Qcd QYH Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa Qkc QN QG Qau Qc1e Qc1f Qc1G Qc1J QKS Qc9J Qc31 QcAM Qaz QcAg QcAh QcAS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yhg0 head region tab input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d(Yi(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yl h=Yl s ->evaluate(QbcD.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yex ev rec watch ->YeF ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->Live ev rec watch pre/\record_words s pre rec/\
band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target Outer KeyGap LogBuf EndBuf Prior.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(Yn _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(Yn _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Out:Ygci s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygcm s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor YgdB YgdD).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start d YA M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yal _ _ Cs YA d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yal _ _ Cp YA d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(Yhfz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout head region tab h early second Outer KeyGap EndBuf Mh Out)as Pair.
set(LayoutAt:=fun x=>band_state head bs tx msg fence first region tab log buf x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ylw s x ev msg).
assert(Shift:forall x z,Ypa x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YhfZ head x z bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((YkD s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y8 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(Ygbm s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H Prior)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((YkD s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y8 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgQ YLK _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygfs s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YgjT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yqt s x z rec Rx W)|].
pose proof Layout as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Yla s ws bs item(proj1 Cx)Placed)as(Low&End).
exact(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work Outer KeyGap LogBuf EndBuf Lx0). }
subst f.
{ destruct(YgQ Yjk _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Yhfi head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer(proj2 Order)EndBuf Lx0). }
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End QcAi.
Module QcAj.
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
Import QFa Qhe QPh Qbk5 Qbk6 QCd Qbmm Qbmj QI1 Qbmi Qee Qb6 Qyq Qbmk Qar QY QT Qc7 Qci QcR QjA Qan QZ QaF Qaj QaD QbG QQ QbS Qab Qai QAZ Qaf QJ Qac Qaa QN QdC QG QcAX QcAZ Q6P Qc31 Qc9I QaR Qc9K Qc9H QlO Qd2 Qap Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ynj origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma creation_child_band region tab sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yd8(w2n cr)(globals entry) ->YgX entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Ycb entry bs tx msg fence first recipient ->YfB origin bs pl rows n bo arr tx log buf address msg fence first lo ->
(exists e,YF origin e) ->YfO pre bs tab ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YE bs)+64<=w2n log ->Y7 pre bs tx msg fence first(band_owns region bs buf) ->Yot pre entry bs tab log buf ->Yot pre final bs tab log buf.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Logs Current SeedPre BaseBS AboveBuf EndBuf KeyGap Rt0 OpenKeep.
pose proof(Yn _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
pose proof SeedPre as(_&_&Bt0&Tk).
pose proof(proj1(proj1 Init))as(h0&_&_&_&_&_&Lim0&_&TF&FM&Top&FH&_).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0/\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:YeF child cr a0).
{ pose proof(proj2 Fr)as(Roof&_).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
transitivity(memory entry a0).
2:exact(OpenKeep a0 Inside).
refine(proj2(Y0D entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YO0 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yca entry p _ _ _ _ _ _(Ya4 entry p _ _ _ _ _ E)C)as Key.
pose proof(Ygiw input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
assert(Old:Yot pre p bs tab log buf).
{ intros q I;rewrite(f_equal memory E:memory p=memory entry);exact(OpenKeep q I). }
pose proof(transfer_switch_band tab region origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys(Yn _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)A) (or_intror Key)Logs Current(YyJ _ _ _ _ _ _ SeedPre Old)BaseBS AboveBuf EndBuf(proj1(proj2 Seed)_ Rt0))as KeepLayout.
transitivity(memory pre a0);[|symmetry;exact(Old a0 Inside)].
refine(proj2(Yhfs pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed(Old a0 Inside))Body Flow Cut _(Yhfp pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit Act Fr))).
- change(YgX(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbN _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yi guestFn_move_ether)by(rewrite(Qci.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yfvi input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:{ rewrite(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good a0 Inside);exact(Old a0 Inside). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End QcAj.
Module QcAk.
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
Import QFa Qbmz Qbn0 QOy QbyG Qbf2 QOz Qbf1 Qbk6 QfM Q6P Qxl QxN Qbfl Qb6 Qblo Qbmh QEP Qag QiZ Qcr Qac Qae Qau Qhe Qbea QbfC Qbxy Qbn1 QbyF QO1 Qbet QblJ Qbk5 QCd Q5T Qee Qyq QbVo Qar QY Qgw QT QU Qb0 Qan QaJ QZ QbD Qap Qbg QbV QFy QaD QQ Qa6 QbO Qab Qai QAn QJ QaV Qah Qaa Qm3 QN QkC QdC QG Qaz Qbf Qc1l QCu Qaq QRd QcAj Qc9J Qc9K Qc31 Qc9H Qc1m.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhg1(head:S) (region:word 64->N->Prop) (tab:word 64) (start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached YA s YfK z/\evaluate(YfK,z)=(Some(panSem.Return v),last) /\
mapped z/\YH ev/\w2n rec+104<=w2n ev/\
w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ybh z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiZ z(strlit "csnap"::YfI) /\Ya z(strlit "child_mark")sp/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\
Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\
Ybv z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycv bs tx msg fence first z sender/\Ycb z bs tx msg fence first ca/\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec/\Yaz a ev rec/\Yaz z ev rec/\
YoH a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,YaM a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->band_state head bs tx msg fence first region tab log buf z ->band_state head bs tx msg fence first region tab log buf last.
Theorem Yhg2 head region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycl s ->YfO head bs tab ->88<=w2n bs ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YE bs)+64<=w2n log ->Yhg1 head region tab boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good Placed Outer BaseBS AboveBuf EndBuf KeyGap.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaO _ _ _ _ Dispatch))as Time.
unfold Yhg1.
pose proof(YhQr input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Dispatch Clock Floor Front Before After Layout Good Placed)as Rel.
intros a z last ev rec ca sender sp m v Data(X&Old).
split;[exact(proj1(proj2(Rel a z last ev rec ca sender sp m v Data)_ X))|].
destruct Placed as(parent&pr&_&_&_&E0&_).
destruct Data as(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Ygir YA s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXH input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Ym7 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key YqC ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&BT0x&TF0&FM0&Top0&FH0&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Ynj s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgzX s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Mem:Yot z entry bs tab log buf).
{ pose proof Outer as(_&_&BT0&TK).
intros q I;apply Lower.
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log s buf address lo kb msg fence first region tab sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke Good(ex_intro _ parent E0)
(YyJ _ _ _ _ _ _ Outer Old)BaseBS AboveBuf EndBuf KeyGap X Mem)as Final.
intros q I;rewrite(f_equal fst End:memory last=memory final), (Final q I);exact(Old q I).
Qed.
End QcAk.
Module QcAl.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qeb QaB Qhe Qb6 Qbeb QY QT QU QQ Qac Qah Qaq QdC Qas QaQ Qae Qbq QaW Qcp Qay Qc9c QbXl Qea.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdZ 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem Yhg3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->Ycb s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->88<=w2n bs ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaD created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Ypj in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybn s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yx stored=Yx row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yx stored))in Stored;change(Yj s tx 56=Word(Yx row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ylk s mid 56 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
intros Base.
pose proof(proj1(proj2(proj2 Ready))created_row _ Member Cell)as Bound.
refine(YheY s mid hp row addr bs tx Map Ptr Hi Live Base ltac:(lia)ltac:(lia)ltac:(lia)_).
right;exists en,fin,value;exact(conj Entry(conj Exit(conj T(conj K(conj V Body))))).
Qed.
End QcAl.
Module QcAm.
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
Import QGo Qjp Qhe QXT QblB QbkM QSa QbeT QCu Qb6 Qblt Qblo QDN QbNG Q0f Qar QT QU Qan Qr8 QaJ Qaj Qvc QCC QaD QQ QbS Qa6 Qab Qai QJ QaV Qb8 Qac Qah Qaa QN QdC QG Qaz Qae Qc9O QcAE Qc9K Qc9I QaR Qc9H Qc31 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Theorem Yhg4 tab region input ctxt initial k sys d(s t:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yba boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->YfO s bs tab ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Y7 s bs tx msg fence first(band_owns region bs buf) ->Yot s t bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Yn _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaO _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yi guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Yb8 s z bs tx msg fence first/\Rows z/\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya4 s g bs tx msg fence first E)as Pass.
pose proof(Yca s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Root.
destruct(YZd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(Ygw6 input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K(YcN s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(YcK s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(Yghg s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Rz&Cz).
pose proof(Yse z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Yb8 s u bs tx msg fence first)by(intros X H;exact(proj1(Yxy z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru&Cu).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(Ylm input ctxt initial k d _ u D Sd(Yn _ _ _ _ _ _ Path At))as(base&BG&K).
pose proof(proj1 New)as(_&_&_&_&_&_&_&_&_&_&_&_&B&_).
rewrite B in BG;injection BG as<-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof Ru as(prior& (rn&_&_& (ptr&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof New as(R&Index&Ord1&All).
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Yca s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Key)as Kg.
destruct(Ylf g bs tx msg fence first ca Kg(proj1(proj2 Tg)))as(Tk&Bk).
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
assert(Mem:memory g=memory s)by exact(f_equal memory E).
destruct(Yhe9 input ctxt initial k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Visit)U P Get ltac:(lia) (proj1 Tg)Floor ca Tk Bk Arg(Ya4 s g _ _ _ _ _ E _ Rt)
(YyJ s g bs tab log buf Outer ltac:(intros q Iq;now rewrite Mem))High ltac:(lia)EndBuf)as(_&Band).
destruct Live as(p&_&_&_&Hp&_&_&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold Yo in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
assert(Init:Yot s u bs tab log buf).
{ intros a InBand.
pose proof Outer as(_&_&G1&G2).
assert(Bounds:w2n bs<=w2n a/\w2n a+8<=w2n tx).
{ destruct InBand as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia)ltac:(lia)),(Band a InBand),Mem;reflexivity. }
pose proof(YhfP bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb tab
M0(Yn _ _ _ _ _ _ Site At)Base Span Gap Order High After New K Ru Cu A(or_intror(Yca s u _ _ _ _ _ _ Pass Key))Body(YyJ _ _ _ _ _ _ Outer Init)ltac:(lia)AboveBuf EndBuf)as Last.
intros q Iq;rewrite(f_equal memory End:memory t=memory last),(Last q Iq);exact(Init q Iq).
Qed.
End QcAm.
Module QcAn.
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
Import QGo Qjp Qbn2 Qhe QbkL QblA Qyf Qbn3 QblC Qbet Qbfl Qbev Qblo QDN QbNG Qyq Qbmb Qar QT Qan Qr8 QaJ Qaj QCC QaD QQ Qa6 Qab Qai QJ Qb8 Qac Qaa QN QdC QG Qaz Qb6 QcAl QcAm QcAE Qc9K Qc9I QaR Qc9H Qc31 QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yhg5 tab region input ctxt initial k sys d(s z:S)ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d(Yi guestFn_start_child)s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Tables s ->Ycb s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yba boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Rows s ->Cache s ->creation_trace s ca z ->YfO s bs tab ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Y7 s bs tx msg fence first(band_owns region bs buf) ->Yot s z bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F)Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(Yn _ _ _ _ _ _ Path Del)as Da.
pose proof(Yn _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yl y=Yl x ->Rows x ->Cache x ->Rows y/\Cache y).
{ intros x y Eq R C;exact(conj(YcN x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(YcK x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra&Ca).
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta&Ka).
destruct(Ylm input ctxt initial k d _ a D Sd Da)as(base&BG&K).
pose proof(proj1 Ta)as(_&_&_&_&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in BG;injection BG as<-.
destruct(Ygud bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb&Cb).
destruct(YgiC input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&Transfer&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd(Yn _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ygw5 c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YSP c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first v e ca E Tv(Yca c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(Yn _ _ _ _ _ _ Path Inc)as De.
pose proof(YhfO bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb tab
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done(YyJ s a bs tab log buf Outer ltac:(intros q I;now rewrite(f_equal memory A:memory a=memory s)))ltac:(lia)AboveBuf EndBuf)as Clear.
pose proof(Yhg3 c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk ltac:(lia))as Marked.
assert(Init:Yot s e bs tab log buf).
{ intros q I.
pose proof Outer as(_&_&G1&G2).
assert(Bounds:w2n bs<=w2n q/\w2n q+8<=w2n tx).
{ destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(f_equal memory E:memory e=memory v),(Marked q(proj1 Bounds)(proj2 Bounds)),
(f_equal memory B:memory c=memory b),(Clear q I),(f_equal memory A:memory a=memory s);reflexivity. }
pose proof(Yhg4 tab region input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run(YyJ _ _ _ _ _ _ Outer Init)AboveBuf EndBuf(Ya4 v e _ _ _ _ _ E _(Pass _(Ya4 b c _ _ _ _ _ B _(proj1(proj2 Transfer _(Ya4 s a _ _ _ _ _ A _ Rt)))))))as Nonce.
intros q I;rewrite(f_equal memory F:memory z=memory f),(Nonce q I);exact(Init q I).
Qed.
End QcAn.
Module QcAo.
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
Import QGo Q0x Qjp Qhe Qbet Qbn4 Qbk5 QhH QfM Qxl QDN QbNG Qyq QbVo QEP Qar QT Qan Qr8 QaJ Qbg QaD Qa6 Qai QJ Qac QN QdC QG Qaz Qae Qbf QcAn Qc9K Qc9I QaR Qc9H Qc31 QZ Qm3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yhg6 tab region input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call boot main sys ->reached main sys YA d ->reached YA d(Yi guestFn_start_child)en ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Ycb en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yl t=Yl z ->storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->YfO a bs tab ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Y7 a bs tx msg fence first(band_owns region bs buf) ->Yot a t bs tab log buf.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws&item&L&Work&PW&Placed&LL&C&Gap&Rows).
pose proof Rows as Ra;pose proof C as Ca.
destruct(Yla a ws bs item(proj1 Ca)Placed)as(Base&Span).
assert(Initial:Yot a en bs tab log buf).
{ pose proof Outer as(_&_&G1&G2).
pose proof Rt as(h0&_&_&_&_&_&Lim0&BT&TF&FM&MF&FH&_).
change(w2n h0<=scratchStart)in Lim0.
intros q I;apply Outside.
destruct I as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
pose proof(YbD _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(Yhg5 tab region input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(Yjj boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace(YyJ _ _ _ _ _ _ Outer Initial)AboveBuf EndBuf(Yi0 a en _ _ _ _ _ _ Rt Dom Byte _ _))as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YwG a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;lia.
- intros q I;rewrite(f_equal memory End:memory t=memory z),(Result q I);exact(Initial q I).
Qed.
End QcAo.
Module QcAp.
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
Import Qbea QbfC Qbxy Qbn1 QbyF QO1 Qbet QblJ QCd QbVo Qgw Qbg QFy QAn QaV Qah Qm3 QkC Qbf Qc1k Qc1m QCu Qbk6 Qaq QbeV Qbms Qby4 QbcF Qbcl Q0m Qby9 Qbcn Qhe Qby0 Qby1 Qbei QbyA Qbmt QbyB Qbcp Qbxz Qby3 Qbk5 Q5T QB9 QbyE Qbfh Qee QbmH Qyq Qar QY QT QU Qav Qh5 Qb0 Qsq Qan QaJ QZ QbD Qap QbV QaF Qf1 QaD QaU QbEM Qcd Qbn QQ Qa6 QbO Qbk Qab Qai Qcr QJ Qac Qaa QN QdC QG Qaz Qi1 QcAk QcAo Qc9J Qc9K Qc9H Qc31.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhg7(head:S) (region:word 64->N->Prop) (tab:word 64) (start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,Yi(YaA op)=creation_body second ->reached YA s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yaf r ->
(forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YgiD y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz after ev rec ->Ybv after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Ycb after bs tx msg fence first ca ->YoH after ev rec ->Yj after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,YaM after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Ynj s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->band_state head bs tx msg fence first region tab log buf after ->band_state head bs tx msg fence first region tab log buf y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycl y).
Theorem Yhg8 head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->YfO head bs tab ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->Yhg1 head region tab start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yhg7 head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Next. unfold Yhg7.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step(Rt&Old).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(Yn _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Entry At))as Ma.
destruct(Yh0P a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YgiO a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(Yn _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(Ygii en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgwK input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhKY input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(YeX a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Ygj1 a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
assert(Rel:YrT a z bs tx msg fence first).
{ refine(Yqg a en z _ _ _ _ _ _(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(Yi0 a en bs tx msg fence first X R(YbD _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
+intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr0 len I)as(_&_&Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold YB in C0;lia. }
pose proof(Yhg6 tab region input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step(YyJ _ _ _ _ _ _ Outer Old)AboveBuf EndBuf Rt)as TraceBand.
assert(AtZ:band_state head bs tx msg fence first region tab log buf z)by exact(conj(proj1(Rel _ Rt))(YHo _ _ _ _ _ _ _ Old TraceBand)).
destruct(Yghz en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(band_state_frame head z y bs tx msg fence first region tab log buf E AtZ)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yep z y ev rec(f_equal(@Yy _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(band_state_frame head last y bs tx msg fence first region tab log buf(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(Yn _ _ _ _ _ _ Reach(Yn _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfI ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
refine(Next a z last ev rec ca sender sp m v _ AtZ).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfI List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgW a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yi0 a en bs tx msg fence first owns R(YbD _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QcAp.
Module QcAq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QkL QCV Qhe QCd QSa Qbbt QfM QbbE QbeT Qxl QHV Q1z QbbY Qee Qb6 Qbbu Qblt Qbfg Qblo Qyq QEP Qar QT QU Qb0 Qan Qap Qaj QaD QgB QQ Qa6 QSw Qai QJ QaV Qac Qah Qaa QaR QN QkC QG Qae Qa5 Qc1K Qc1U QKS Qaq Qc9O Qc9N Qc9J Qc9K Qc9H Qc31 Qaz QZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yhg9 head region tab input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yi guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->exists u last v,reached nonce x(Yi guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\
Ycv bs tx msg fence first u addr/\Live ev rec a u/\band_state head bs tx msg fence first region tab log buf u/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yi guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run Outer KeyGap LogBuf EndBuf Prior.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yi guestFn_get_account)g ->Yl g=Yl x ->Ya g(strlit "addr")addr ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\YeT g z bs tx msg fence first/\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yca x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Key.
destruct(Ygb3 input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(Ylf g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(YeX g ev rec St)as(sp&Sp&Low&Cap).
destruct(Ygkf input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yd6 g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgTf input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaO _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Yf5 g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y6T input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yghh x t rv addr M Arg _ Run)as Case.
2:destruct Case
as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(Ygb2 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(Yhg x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgW z u _ _ _ _ _ addr Keep).
apply(Ylu bs tx msg fence first g z addr Preserve).
exact(YgW x g _ _ _ _ _ addr(Ya4 x g _ _ _ _ _ E)Mode). }
assert(HeldU:band_state head bs tx msg fence first region tab log buf u).
{ destruct(band_state_frame head x g bs tx msg fence first region tab log buf E Prior)as(Rg&Old).
pose proof(YyJ _ _ _ _ _ _ Outer Old)as Seed.
enough(Ok:band_state g bs tx msg fence first region tab log buf z).
{ destruct Ok as(Rz0&Band);split;[exact(Keep _ Rz0)|].
destruct Rz0 as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
pose proof Outer as(_&_&G1&G2).
intros q Iq.
assert(Range:w2n bs<=w2n q/\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(pose proof(proj1 Order);lia)ltac:(lia)),(Band q Iq);exact(Old q Iq). }
pose proof Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yd6 g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YoS g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Yf5 g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Yhe6 input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+pose proof(Yca x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Held.
destruct(Ylf g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Yhe9 input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
pose proof Finish as((_& ((R1&C1) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhe x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite<-(f_equal memory E:memory g=memory x).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yy _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaO _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
enough(Band:Yre g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yd6 g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YoS g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Yf5 g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgxZ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Yca x g bs tx msg fence first addr(Ya4 x g _ _ _ _ _ E)Mode)as Held.
destruct(Ylf g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Ygxg input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QcAq.
Module QcAr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjp Qhe QbkL Qbk5 QhH QfM Qxl Q1z Qee QbNG Qyq Q0f Qty QEP Qar QT QCZ QU Qr8 QaJ Qap QCC QaD QQ Qa6 QJ Qaa QN QG Qaz QbYj QbhR QCu Qc1v QcAE Qc9J Qc9K Qc9H Qc31.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhgA head region tab input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(Yi guestFn_modify_state_commit)u ->mapped start ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yi guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->YfO head bs tab ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf u ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run Outer AboveBuf EndBuf(Rt&Old).
split.
{ exact(proj1(Qc1v.YhRA s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run _ Rt)). }
destruct LiveU as(((_&Stack&_) & ((Rows&Cache) &_) & ((Ix&_) &Fields&Links) &_) &_).
destruct Layout as(ws&item&L&Work&PW&Placed&LL&Cx&Sep&Seed).
destruct Stored as(w&q&items&_&_&Pu&_&Cu&_).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y4d u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
pose proof At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
destruct(Yla s ws bs item(proj1 Cx)Placed)as(Base&Span).
refine(YHo _ _ _ _ _ _ _ Old _).
exact(YhfP bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr L ws item kb tab
M0(Yn _ _ _ _ _ _ Site Path)Base Span Sep Order High After(conj RM(conj Index(conj Floor All)))K At(Cache ws item kb Cx)Arg Key Run(YyJ _ _ _ _ _ _ Outer Old)ltac:(lia)AboveBuf EndBuf).
Qed.
End Loss.
End QcAr.
Module QcAs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeQ Qby4 Qbbp QMK Qby1 QbmH QIx QFa QZc QbyA Qbk5 Qbk6 QCd QB9 QbyC QbyD QOZ Q1z Qbfi Qee Qb6 Qyq QbVo Qar QY QT QU Qb0 Qan QaJ QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qah Qaa QaR QN QkC QdC QG Qaz Qc1t QKS Qc1G Qc1M Qc1u Qc1v QcAq QcAr Qc9J Qc31.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition YhgB(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yi guestFn_increment_nonce)en/\
Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\
Live ev rec(ev+n2w 112)%w en/\band_state head bs tx msg fence first region tab log buf en/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\
evaluate(Yi guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\
Ya after(strlit "sender_address")addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Definition YhgC(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Yaz after ev rec/\band_state head bs tx msg fence first region tab log buf after/\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
Ynj s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
Ym7 u after bs tx msg fence first/\
Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\
Ycv bs tx msg fence first after addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem YhgD input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YfO head bs tab ->w2n log+YJ+24<=w2n buf ->w2n buf<=w2n tx ->YhgB start kb post last ev rec ca o ->exists hit,YhgC start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack Outer AboveBuf EndBuf(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Res&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(Yhg9 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run Outer KeyGap ltac:(lia)EndBuf Res)as(u&t&v&At&A&KeyU&Lu&Ry&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
pose proof(YhgA s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit Outer AboveBuf EndBuf Ry)as Rel.
destruct(YhKu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(Ygki s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yy _)E:Yy after=Yy t)as Data.
pose proof(YeO u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yel t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yep t after ev rec Data St)|].
split.
{ exact(band_state_frame head t after bs tx msg fence first region tab log buf E Rel). }
split;[exact(Yjj start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y7P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QOZ.Yln(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(Ygw t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgW u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End QcAs.
Module QcAt.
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
Import Qeb QbMa QbMb QbMc Qbbb Qcy Qar QY QT QU QnK QaH QQ QJ Qac QnS QaI QaR QN Qaq Qas QK9 QaQ Qae Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Qjh Qeb QaA QaB Qc9I Qc31 Qc9H Qfo Qcy Qar QY QT Q2P QU QcQ Qan QZ Qaj QU2 QgT QOL QQ QbS Qaj8 Qs4 Qn5 QML Qxn Q5I QSw QWq Qab Qai QiQ QJ Qgl Qac QgF Qaa Qbh QaI QaR QNe QN Qaq QG Qaz Qae Qbo QxJ.
Import Qc9N Qc9M QnS Qc9O Qc9J Qc9K.
Theorem YhgE {F}(x y:state 64 F)addr val bs pl rows n bo arr tx log builder msg fence first head region outer buf:mapped x ->Yao x bs pl rows n bo arr tx log builder msg fence first ->Ye6 x bs 72 20 addr ->Ya x(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->YfO head bs outer ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf y.
Proof.
intros M RM Q A Mark Initial Gap L(Rt&Old).
pose proof(YyJ _ _ _ _ _ _ Initial Old)as Seed.
set(owns:=band_owns region bs buf)in*.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 x bs tx msg fence first O)by exact(YqH x bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
assert(Post:Y7 y bs tx msg fence first O/\YfO y bs outer/\frozen O bs x y).
{
pose proof Q as(hp&row&H&Slot&_).
destruct(YoV x y bs(Yx row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(Yhe7 outer bs tx msg fence first O BsR TxR MsgR x x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body(conj RO(conj Seed(fun _ _=>eq_refl)))).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yx row));rewrite Entry;exact(proj2 Slot).
}
destruct Post as(ROz& (_&Final&_) &Fz).
split;[exact(Yej y bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
refine(YHo _ _ _ _ _ _ _ Old _).
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YE bs),(Yc6(YE bs)(YCG buf)).
split;[left;right;auto|unfold YB,Yc6;rewrite Yhdo by lia;lia].
- apply Fz;split;[rewrite Yq by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YB;rewrite Yq by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QcAt.
Module QcAu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbbW QZc QU7 QbbE Q1z QbbY QIy Qbvv Qyq QbVo Qar QT QU Qkd Qb0 Qap QaD QaZ QQ Qab QJ Qac Qah Qby Qadl QaR QN Qa5 Qc1O QKS Qc1M Qbxz QcAR Qc9J Qc31 Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem YhgF(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in
mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya x(strlit "contract_address")ca ->Yw7 x(Yaa(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YtS,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout Outer KeyGap B128 Held.
destruct(Ykg x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold YtS in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YnY p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YnY extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
exact(band_state_frame head z(set_locals(locals x)z)bs tx msg fence first region tab log buf eq_refl(Yhfg head region tab x z ev rec YnY p l sh _ bs pl rows n bo arr tx log buf msg fence first
M Fr Ga(proj1(proj2 Wa))Lx Enter Body I(ex_intro _ ca(conj Arg Safe))Outer KeyGap B128 Held)).
Qed.
Definition YhgG(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post YgO u/\Yl u=Yl post/\
evaluate(YtS,u)=(None,w) /\reached after_sender post YgaB w/\
Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\
(storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf w) /\
record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\
evaluate(YgaB,w)=(o,final) /\Yl last=Yl final.
Theorem YhgH(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya post(strlit "contract_address")ca ->Yw7 post(Yaa(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->band_state head bs tx msg fence first region tab log buf post ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->128<=w2n buf ->Yga0 post last o ->YhgG start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Outer KeyGap B128 Warm.
destruct(YgaF s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(YhL _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:Yw7 u(Yaa(memory u)ev 168)ca).
{ change(Yw7(Yl u)(Yaa(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
pose proof(Yjj start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(YhKZ s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(YhgF start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Outer KeyGap B128(band_state_frame head post u bs tx msg fence first region tab log buf Eq Held)).
Qed.
End Loss.
End QcAu.
Module QcAv.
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
Import Qbe QbZc Qblt Qaj QaV Qb8 Qah Qm3 QCV QbbZ QZc Qbxz QfM QbbE Qxl Q1z QbbY Qbbn Qbmu Qblo Qyq QEP Qar QT QU Qfa Qb0 Qan Qap QaD QQ Qa6 QSw Qab Qai QJ Qac Qaa QaR QN QG Qa5 Qc1T Qc1p Qc1M QKS Qc1G QbmH QNO QcAu QcA0 Qc9J Qc31 Qc9g Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Theorem YhgI head region tab ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in
88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->Held en ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns&R&Own)Live Run Outer KeyGap LogBuf EndBuf Prior.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:Y7 x bs tx msg fence first owns)by(exact(Yi0 en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YUH x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
pose proof(YaO _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Tk Bk))eq_refl(proj1 Ix)Outer KeyGap LogBuf EndBuf(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Prior))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Yhee head y _ bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf _ Keep).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition YhgJ(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YTd v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\
(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YTd,v)=(o,final) /\Yl last=Yl final.
Theorem YhgK input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YfO head bs tab ->w2n(YE bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YhgG s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->YhgJ start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf(u&w&fin&_&_&_&At&Key&L& (LayoutX&Res) &_&High& (owns&R&Own) &Run&Exit).
destruct(YgaH w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ygab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yla w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yre en z ws bs).
{ exact(Ygzy ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
split.
2:{ refine(band_state_frame head z v bs tx msg fence first region tab log buf eq_refl _).
exact(YhgI head region tab ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read Outer KeyGap LogBuf EndBuf(band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res)). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhe w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcE s ev rec St)Q))).
- exists more;exact(conj(Yhg z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End QcAv.
Module QcAw.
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
Import Qbbp QMK QZc Qby0 QNP QbbG Q1z QbmH QNO Qyq Qar QY QU Qap Q0E QaD QQ Qhy Qab QJ Qac Qaa QaR QN Qc1q Qby1 Qc1G QKS Qc9J Qc31 QcAM Qaz QcAv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition YhgL(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YGc v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YGc,v)=(o,final) /\Yl last=Yl final.
Theorem YhgM start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YfO head bs tab ->w2n(YE bs)+64<=w2n tx ->w2n buf<=w2n tx ->YhgJ s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yv3 ev rec v last/\refund_path v last) \/YhgL start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Outer Order EndBuf(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ygar ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YQP post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:Yv3 ev rec v final).
{ refine(YgZ0 ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[YjD List.In]in*;tauto. }
split;[|exact(refund_trans v final last(YhKe v final ev Fr(conj G(conj D(conj B W))))(YBX final last Exit))].
exact(YwF ev rec v final last Back(YJO ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YQP post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(YYB start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhKe v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(YhfZ head v u bs tx msg fence first region tab log buf Outer Order EndBuf(YhKe v u ev Fr Move) (proj2 Lv))as Held.
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj(conj StoredU Held)(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QcAw.
