From Candidate Require Import ProofBatch0047 ProofBatch0069 ProofBatch0054 ProofBatch0053 ProofBatch0006 ProofBatch0034 ProofBatch0070 ProofBatch0068 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0040 ProofBatch0011 ProofBatch0000 ProofBatch0055 ProofBatch0013 ProofBatch0012 ProofBatch0007 ProofBatch0029 ProofBatch0002 ProofBatch0063 ProofBatch0024 ProofBatch0003 ProofBatch0074 ProofBatch0077 ProofBatch0043 ProofBatch0079 ProofBatch0038 ProofBatch0039 ProofBatch0072 ProofBatch0036 ProofBatch0021 ProofBatch0076 ProofBatch0020 ProofBatch0001 ProofBatch0046 ProofBatch0023 ProofBatch0071 ProofBatch0049 ProofBatch0032 ProofBatch0018 ProofBatch0035 ProofBatch0037 ProofBatch0025 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0052 ProofBatch0022 ProofBatch0014 ProofBatch0061 ProofBatch0065 ProofBatch0056 ProofBatch0026 ProofBatch0004 ProofBatch0008 ProofBatch0005 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0041 ProofBatch0078 ProofBatch0045 ProofBatch0060 ProofBatch0059 ProofBatch0019 ProofBatch0058 ProofBatch0062 ProofBatch0010 ProofBatch0075 ProofBatch0073 ProofBatch0064 ProofBatch0066.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src Require combin.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Sorting Require Permutation.
Module Qb8O.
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
Import Qat QeX QfS QBX QaT Qa9 QT QJ QZ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 QaR QlO QCf Qbv QfO QeX Qb8N QdO QBX.
Lemma YezV {F}(s:state 64 F)hp dir parts records zones:YcW s hp dir parts records zones ->Yl s dir 24=Word(n2w 0) ->YcW s hp dir parts(fun _=>False)(fun _ _ _ _=>False).
Proof.
intros(H&Name&Low&Bounds&Index&Lists)Count.
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- destruct Index as[Empty|((keys&nodes&ord&half&pos&next&Apart&Ready&Nx&Twice&_) &_)].
+now left.
+pose proof(proj1(proj1 Ready))as(_&_&_&_&_&_&_&_&_& (_&Pos) &_).
change(Yl s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as<-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- constructor;intros;contradiction.
Qed.
Theorem YezW {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence packet bytes:YFP s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->w2n fence<=w2n packet ->Yl s dir 24=Word(n2w 0) ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Gap Count.
pose(none:=fun _:word 64=>False);pose(empty:=fun(_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall q len,YcP parts records zones q len ->YcP parts none empty q len).
{ intros q len(Cover&_);split;[exact Cover|split;intros;contradiction]. }
exists hp,parts,none,empty,old,fresh,index;do 18(split;[shelve|]).
{ intros p len S;left;pose proof(proj2 Reads index Name Ready p len S);lia. }
Unshelve. all:try assumption.
- exact(YezV s hp dir parts records zones Dir Count).
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[|exact(proj2 Reads)]|intros;contradiction].
intros p len[Q|[(R&_)|(ad&k&A&_)]];[exact(proj1 Reads p len(or_introl Q))|contradiction|contradiction].
Qed.
Theorem YezX {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->YFP s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl s dir 24=Word(n2w 0) ->w2n msg+176<=w2n(load_table(memory s)msg 152) ->w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap Catalog Count.
exact(YezU s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Tables Own Gap(YezW s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Gap Count)).
Qed.
End Qb8O.
Module QFn.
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
Import Qau Qat QaQ QbU Qcv QG QQ QT QN QJ Qab QU Qad QeX QdO QcH QavI Qef.
Open Scope N_scope.
Import QaT Qas QeX QOQ QiL Qazc Qat QbV Qa9.
Definition Yry {F}(s:state 64 F)hp parts records zones ix:=YaB s hp ix/\ forall b len,YV ix b len ->YcP parts records zones b len.
Theorem YezY {F}(start en b u z:state 64 F)hp dir parts records zones f(vs:list(panSem.v 64))cmd ls rt rv ix:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\forall a,YcI key 20 a ->exists base len,parts base len/\YD base len a) ->Yry u hp parts records zones ix ->exists top more rs zs,w2n hp<=w2n top<=w2n Yy/\YpJ hp parts records zones more rs zs/\ YcW z top dir more rs zs/\ Yry z top more rs zs ix.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand(Ready&Protect).
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al Bound Operand)as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|split]]].
- destruct Ready as(Low&Width&Stride&Contents);split;[exact Low|split;[exact Width|split;[exact Stride|]]].
apply(Ygu u z hp top _ _ _(table_lanes ix)_ Contents(proj1 Grow)Width eq_refl(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros p n a Seg Cell;exact(Keep p n a(Protect p n Seg)Cell).
- intros p n Seg;apply(Y1i hp parts records zones more rs zs p n(Protect p n Seg) (proj2(Ydw u hp ix p n Ready Seg))Step).
Qed.
End QFn.
Module Qb8P.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qayo Qat QCe QtM QsF Qaym Qa9 QcC Qb5 Qbh Qae.
Open Scope N_scope.
Import Qb8O QdO QFn QPp QE0 QZ QCf.
Theorem YezZ {F}(s:state 64 F)prior dir buf hp parts records zones:YeNb prior buf dir buf s ->YcW s hp dir parts records zones ->Yl s dir 24=Word(n2w 0) ->exists ix more,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) /\Yaw ix=60/\ (forall b len,parts b len ->more b len) /\ YcW s hp dir more(fun _=>False)(fun _ _ _ _=>False) /\ Yry s hp more(fun _=>False)(fun _ _ _ _=>False)ix.
Proof.
intros(top&acc&ks&ns&ord&half&ix&H&A&FH&Hi&PB&GA&Base&AT&AS&GI&Width&Ready&Span&Sep)Dir Count.
destruct(YezV s hp dir parts records zones Dir Count)as(Hp&Name&Low&Bounds&Index&Lists).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
rewrite Name in GA;injection GA as<-.
pose(more:=fun b len=>parts b len \/YV ix b len).
assert(Protected:YTJ s hp dir(YV ix)(YAc Y25)).
{ apply(Y4Q _ _ _ _ _ ks ns ord half).
apply(Y9j s s hp hp dir _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply YeM9;intros b n B c k C;exact(Sep c k b n(or_introl(or_intror C))B). }
exists ix,more;split;[exact GI|split;[exact Width|split;[intros;now left|split]]].
- split;[exact Hp|split;[exact Name|split;[exact Low|split]]].
+intros b n[Part|Seg];[exact(Bounds b n Part)|].
destruct(YaQ s hp ix Ready)as(B&_&Str&Live).
exact(YcE s hp _ _ _ _ Live B Str b n Seg).
+split;[|constructor;intros;contradiction].
left;destruct Index as[(k&nd&o&h&Ly&Head&E&Min&Ak&An&Ao&End&Apart)| ((k&nd&o&h&pos&next&Apart&R&Nx&Twice&_) &_)].
*exists k,nd,o,h;split;[exact Ly|split;[exact Head|split;[exact E|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros p n[Part|Seg];[exact(Apart p n Part)|].
apply(YeM9(YV ix)dir k nd o(2*h));[|exact Seg].
intros b len B c m C;apply(YLT s hp dir _ _ parts c m b len Protected);[|exact B].
apply(YYj s hp dir parts(YAc Y25)k nd o h c m);[left;auto 12|exact C].
*pose proof(proj1(proj1 R))as(_&_&_&_&_&_&_&_&_& (_&Pos) &_).
change(Yl s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as<-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- split;[exact Ready|intros b n Seg;split;[exists b,n;split;[now right|split;lia]|split;intros;contradiction]].
Qed.
End Qb8P.
Module QB5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qayo Qat Qa9 Qb5.
Open Scope N_scope.
Import QdO QeX QFn QZ QCf Qb8P Qlq QEZ QAW.
Definition YlV {F} X(s:state 64 F)dir packet hp parts records zones:=YyT X s dir packet hp parts records zones/\ exists ix,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry s hp parts records zones ix.
Theorem Yeza {F}(s:state 64 F)prior bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YyT X s dir packet) ->YeNb prior buf dir buf s ->Yl s dir 24=Word(n2w 0) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) &origin&registry&regions&Inv&Ac&Private) &IX)Slab Count.
destruct(YezZ s prior dir buf hp parts records zones Slab D Count)as(ix&more&Named&Size&Extend&Dir&Protected).
pose(none:=fun _:word 64=>False);pose(empty:=fun(_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall b len,YcP parts records zones b len ->YcP more none empty b len).
{ intros b len((p&m&P&L&U) &_);split;[exists p,m;auto|split;intros;contradiction]. }
split;[exact T|exists hp,more,none,empty,old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|split;[|exists ix;auto]].
+destruct Warm as(M&warm&Rows&Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R&P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+exists origin,registry,regions;split;[exact Inv|split;[exact Ac|]].
intros p len Owned;split;[intros ad Bad;contradiction|intros q m(ad&k&Bad&_);contradiction].
Qed.
Lemma Y3j {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YyT X s dir packet).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat&Storage&_) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat Storage)|exact IX].
Qed.
End QB5.
Module Qb8Q.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaX QaH Qas Qby Qb5 Qab QJ.
Open Scope N_scope.
Import Qbh Ql7 QaJ Qat Qb5 Qw6 Qlq QqU QtM QB5.
Lemma YHb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yj t=Yj s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X t dir packet).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) & (origin&registry&regions&Before&Accounts&Private) &ix&Named&Width60&Live&Guard) &IX)].
assert(Move:forall h reg rs,Ydn s h reg rs ->Ydn t h reg rs).
{ intros h reg rs G;eapply YlZ;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
assert(After:YlV X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(Yl0 X origin s t hp registry regions packet Frame Before)|split;[change(YgV(Yj t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(YaB(Yj t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YC0 _ _ _ _ _ _) /\ _=>split;[|exact After]end.
all:try match goal with|- _/\ YC0 _ _ _ _ _ _=>split;[exact Packet|eapply YeZR;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(YuX s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
Qed.
End Qb8Q.
Module QBD.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qat Qb5 QcC QcF Qab.
Definition YrP {F}(s t:state 64 F):=forall top item,Yn t top ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo item)) ->YaB t top item ->exists hp,Yn s hp/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo item)) /\YaB s hp item.
Lemma Yezb {F}(s t:state 64 F)hp top r:Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo r)) ->YaB s hp r ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo r)) ->YaB t top r ->YrP s t.
Proof.
intros P A B C D h q _ N R;assert(q=r)by(apply(Yba t h top q r(YaQ t h q R)(YaQ t top r D));rewrite C in N;now injection N).
subst q;exists hp;auto.
Qed.
Lemma YCR {F}(s t:state 64 F):Yj t=Yj s ->YrP s t.
Proof.
intros E hp r H N R;exists hp;split;[change(Yn(Yj t)hp)in H;now rewrite E in H|split;[change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo r)))in N;now rewrite E in N|change(YaB(Yj t)hp r)in R;now rewrite E in R]].
Qed.
Lemma YFU {F}(s t u:state 64 F):YrP s t ->YrP t u ->YrP s u.
Proof. intros A B h r H N R;destruct(B h r H N R)as(p&P&G&Ready);exact(A p r P G Ready). Qed.
End QBD.
Module Qb8R.
Import Base.
Import words.
Import panSem.
Import QdO QsF QCe QCz QDx QPp QE0 QCf.
Open Scope N_scope.
Definition Yezc(P Q:word 64->N->Prop)b len:=P b len \/Q b len.
Theorem Yezd {F}(s:state 64 F)hp dir P Q records extra az bz:YcW s hp dir P records az ->YcW s hp dir Q extra bz ->YcW s hp dir(Yezc P Q)(fun p=>records p/\extra p)(YI5 az bz).
Proof.
intros D E;pose proof(Yey5 s hp dir P Q records extra az bz D E)as(H&Name&Low&PB&I&Lists).
destruct E as(_&_&_&QB&J&_).
set(vals:=fun p=>records p/\extra p).
pose proof(I:YTJ s hp dir P(Ye3k s P(fun _ p=>vals p)))as AI.
pose proof(J:YTJ s hp dir Q(Ye3k s Q(fun _ p=>extra p)))as AJ.
destruct(YGp _ _ _ _ _ AI)as(ks&ns&ord&half&AT).
split;[exact H|split;[exact Name|split;[exact Low|split]]].
- intros b len[B|B];auto.
- split.
+apply(Y4Q _ _ _ _ _ ks ns ord half).
eapply Y9j;[exact AT|reflexivity|reflexivity|reflexivity|intros;reflexivity| |].
*apply YeM9;intros b len[B|B]c k S.
-- exact(YLT s hp dir _ _ _ c k b len AI(YYj _ _ _ _ _ _ _ _ _ _ _ AT S)B).
-- exact(YLT s hp dir _ _ _ c k b len AJ(YYj _ _ _ _ _ _ _ _ _ _ _ AT S)B).
*intros v V u Agree;exact(V s(fun _ _ _ _ _=>eq_refl)).
+destruct Lists as[L R C A Pairs Limit];constructor;try assumption.
*intros ad Known;destruct(R ad Known)as(b&n&B&Lo&Hi);exists b,n;split;[now left|auto].
*intros ad k b n Known Z;destruct(C ad k b n Known Z)as(x&m&B&Lo&Hi);exists x,m;split;[now left|auto].
Qed.
End Qb8R.
Module Qb8S.
Import Base Classical.
Import words.
Import panSem.
Import QDx Qlq QEZ QdO QeH QeX QCf Qw6 QAW Qau Qae.
Open Scope N_scope.
Import finite_map.
Import Qb8R QB5 QFn Qb5 Qat.
Theorem Yeze {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp privateParts privateRecords privateZones ix:Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YyT X s dir packet) ->YcW s hp dir privateParts privateRecords privateZones ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->Yry s hp privateParts privateRecords privateZones ix ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet).
Proof.
intros(T&h&parts&records&zones&old&fresh&index&H&Dir&B&Tx&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &origin&registry&R&Before&Accounts&Own) &IX)Private Named Size(Live&Guard).
pose proof(proj1 Private)as P;unfold Yn in H,P;rewrite H in P;injection P as<-.
set(rs:=fun p=>records p/\privateRecords p);set(zs:=YI5 zones privateZones).
assert(Protect:forall b k,YcP parts records zones b k ->YcP(Yezc parts privateParts)rs zs b k).
{ intros b k(C&A&Z);split;[destruct C as(q&m&Q&L&U);exists q,m;split;[now left|auto]|split].
- intros p[O _];exact(A p O).
- intros p j q len[O _] [(v&size&Known&Lower&Upper)_];destruct(Z p j v size O Known);unfold YU;lia. }
assert(JoinDir:YcW s h dir(Yezc parts privateParts)rs zs)by exact(Yezd s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:YxE dir rs zs floor).
{ destruct Floor as(Low&FloorRecord&Min);split;[exact Low|split;[intros p[O _];exact(FloorRecord p O)|]].
intros p j b k[O _] [(q&len&Known&L&U)_];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:YC0 s h(Yezc parts privateParts)rs zs msg).
{ destruct Heat as(C&warm&W&Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(PeerLive&Tab);split;[exact PeerLive|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:YlM registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR&PZ);split;[intros p[O _];exact(PR p O)|].
intros b len(p&j& [O _] & (q&size&Z&Low&High) &_).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold YU;lia. }
split;[exact T|exists h,(Yezc parts privateParts),rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|split;[exists origin,registry,R;auto|exists ix]].
split;[exact Named|split;[exact Size|split;[exact Live|]]].
intros b len Seg;destruct(Guard b len Seg)as((p&m&Q&L&U) &RecordApart&ListApart).
split;[exists p,m;split;[now right|auto]|split].
+intros ad[_ Known];exact(RecordApart ad Known).
+intros ad k q cap[_ Known] [_(v&size&Z&StartQ&EndQ)].
destruct(ListApart ad k v size Known Z);unfold YU;lia.
Qed.
End Qb8S.
Module Qb8T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat QbV Qa9 Qau QaT.
Open Scope N_scope.
Import Parameters.
Import Qas QfS Qb3q QaQ.
Definition builder_indices_apart ac st:=Yau(YV ac)st.
Lemma Yezf ac st:builder_indices_apart ac st ->builder_indices_apart st ac.
Proof. intros A b n c k S T;specialize(A c k b n T S);unfold YU in*;tauto. Qed.
Lemma Yezg {F}(s t:state 64 F)hp top a b a':YaB s hp b ->YaB t top a' ->Yo a'=Yo a -> (a'=a \/w2n hp<=w2n(array_keys(table_arrays_at a'))) ->builder_indices_apart a b ->builder_indices_apart a' b.
Proof.
intros R A Addr Rel Before base len p k S P.
destruct(Yenc t hp top a a' base len A Addr Rel S)as[Old|New];[exact(Before base len p k Old P)|].
destruct(Ydw s hp b p k R P);right;lia.
Qed.
End Qb8T.
Module Qb8U.
Import QBD.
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
Import Qas QaD QhA Qs2 Qau Qat Qa0 QcF Qae QZ Qa9 Qaa QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qas Qaa.
Import alignment.
Import Qs2.
Import SourceSemantics Parameters.
Import Qag QES Qb7k Qb7l Qb7n Qb7m QsF.
Import Qb7s Qb80 QzS QaQ Qas Qaa QcC QdO Qb7o QAW Qb5 Qlq.
Local Abbreviation allocation:=(YhT false).
Import Qb8F Qb4W Qbm QKz Qs2 Qb8G QMP QB5 Qb8S Qb8T Qbv QayR Qld.
Definition Yezh {F}(s:state 64 F)dst:=forall hp ix r,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->YaB s hp r ->Yo r=dst ->builder_indices_apart r ix.
Theorem Yezi {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Ygb s t X in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) -> (forall h r,Yn s h ->YaB s h r ->Yo r=dst ->forall c k,YV r c k ->X c k) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YPR s dir buf ->Yezh s dst ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet) /\ YrP s t/\ YPR t dir buf/\Yezh t dst/\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(YezF s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Yeps s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(YezE s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item0&Named&Width60&Ready60&Guard) &IX).
assert(E:hp=h)by(unfold Yn in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybv s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Yba s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yl s bs(record_offset br)=Word(Yo item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo item0))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item0).
{ destruct Ready60 as(Base&Wi&Wide&Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes item0)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(Yh1 _ _ _ _ _ _ Live Base Wide b len Seg)as(L&Size0&End).
apply(Ylk s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(YfV(YV item0)r)(Yezf r item0 Separated)b len Seg). }
split;[|split;[exact(Yezb s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(YezS t dir buf top item0 NamedT Ret(Span hp item0 H Named Ready60))|split]]].
- refine(Yeze t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60(conj Ret Guard)).
refine(YqC s t hp top dir parts parts records zones Dir M Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Y6G s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(YeyU X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L&Size0&End).
apply(Ylk s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(YfV(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(Yba t h top ix' item0(YaQ t h ix' ReadyI)(YaQ t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(Yba t h top r' q(YaQ t h r' ReadyR)(YaQ t top q New));congruence).
subst ix' r';exact(Yezg s t hp top r item0 q Ready60 New(eq_trans IdT(eq_sym Id))Origin Separated).
- unfold load_table;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&TF&_);unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qb8U.
Module Qb8V.
Import QBD.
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
Import Qas QaD QhA Qau Qat Qa0 QcF Qae QZ Qa9 Qaa QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l.
Import Qb7s Qb80 QzS QaQ Qas Qaa QcC QdO QAW Qb5 Qlq.
Local Abbreviation allocation:=(YhT false).
Import Qbm QKz Qb8G Qrz Qb8U QMP QB5 Qb8Q Qbv.
Lemma Yezj {F}(s t:state 64 F)dir buf:Yj t=Yj s ->YPR s dir buf ->YPR t dir buf.
Proof. intros E Old h r P N R;apply(Old h r);[change(Yn(Yj t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo r)))in N;now rewrite E in N|change(YaB(Yj t)h r)in R;now rewrite E in R]. Qed.
Lemma Yezk {F}(s t:state 64 F)dst:Yj t=Yj s ->Yezh s dst ->Yezh t dst.
Proof. intros E Old h ix r P N A B Id;apply(Old h ix r);[change(Yn(Yj t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo ix)))in N;now rewrite E in N|change(YaB(Yj t)h ix)in A;now rewrite E in A|change(YaB(Yj t)h r)in B;now rewrite E in B|exact Id]. Qed.
Theorem Yezl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->YPR s dir buf ->Yezh s(load_table(memory s)bs 72) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->YrP s t/\YPR t dir buf/\Yezh t(load_table(memory t)bs 72) /\load_table(memory t)tx 40=load_table(memory s)tx 40/\exists Y,(forall b len,X b len ->Y b len) /\Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet) /\ forall h r,Yn t h ->YaB t h r ->Yl t bs 72=Word(Yo r) ->forall b len,YV r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h&os&fs&ws&_&_&_&BL&TL&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YHb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(I:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,Yn en h ->YaB en h r ->Yo r=Yo q ->forall b len,YV r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(Yn(Yj en)hp)in P;now rewrite Entry in P|change(YaB(Yj en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:load_table(memory s)bs 72=Yo q)by(change(theWord(Yl s bs(record_offset YaL))=Yo q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(Yezi en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaL spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(Yezj s en dir buf Entry Span)(Yezk s en _ Entry Away)Body)as(FinalIx&Origin&SpanF&ApartF&ReadF).
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(YezF en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaL spec _ aw addr(n2w 1)ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)as(Final&W&top&row&Hp&R&Id&All).
set(Y:=Ygb en fin X)in*.
assert(Cell:Yl fin bs 72=Yl en bs 72).
{ unfold Yl;apply(W bs 80);[left;left;left;left;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:load_table(memory t)bs 72=Yo q).
{ change(load_table(memory(Yj t))bs 72=Yo q);rewrite Exit;unfold load_table;change(theWord(Yl fin bs 72)=Yo q);rewrite Cell;change(theWord(Yl en bs(record_offset YaL))=Yo q);rewrite D;reflexivity. }
split;[exact(YFU s en t(YCR s en Entry)(YFU en fin t Origin(YCR fin t Exit)))|].
split;[exact(Yezj fin t dir buf Exit SpanF)|split;[rewrite BindT;exact(Yezk fin t _ Exit ApartF)|split]].
- change(load_table(memory(Yj t))tx 40=load_table(memory(Yj s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(YHb fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:YaB fin hp r)by(change(YaB(Yj t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:Yl fin bs 72=Word(Yo r))by(change(Yl(Yj t)bs 72=Word(Yo r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(Yba fin hp top r row(YaQ fin hp r Rf)(YaQ fin top row R));change(Yl en bs 72=Word(Yo q))in D;congruence).
subst r;exact All.
Qed.
End Qb8V.
Module Qb8W.
Import QBD Qas Qai Qaa.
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
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qac QhI Qan Qcw Qag QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import QaD Qas Qb3 Qxc Qb49 Qb7n Qlq QsF QdO Qb82 QeH Qb7m Qb8E QMP Qb8S QB5 Qbv QayR Qb5 Qld Qa9.
Theorem Yezm input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix ->Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->YPR en dir buf ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yd2 last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X last dir packet) /\ YrP en last/\ YPR last dir buf/\load_table(memory last)tx 40=load_table(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(YezD input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(YdV en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Yep3 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yie after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yn in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:YxE dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YkW en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in*;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(Yag true)=Some(ValWord(Yo item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base&W&Wide&Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu en last hp next _ _ _(table_lanes item)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros b len a Seg C;pose proof(Slab b len Seg);pose proof(Yh1 _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD&_);apply Keep;unfold YD in C;lia. }
split;[|split;[exact(Yezb en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(Yeze last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(YqC en last hp next dir parts parts records zones Dir Me Dom Byte Hn(proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:Y6G en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(Yeyv X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(YeyU X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_&_&End).
apply Keep;unfold YD in C;lia.
- exact(YezS last dir buf next item NamedT Ret(Span hp item H Named Ready60)).
- unfold load_table;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h&os0&fs0&ws0&Ptr&A&Lim&BT&TF&FM&MF&FP&_);unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb8W.
Module Qb8X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qd5 Qb8 QdK QaiF Qcd QQ Qah QJ QN QT Qab QY Qai Qan Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkP QaoY Qgg QbO QfS Qad Qae.
Theorem Yezn input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first bs pl rows n bo arr lo buf hp,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)first/\Yj first=Yj b/\ (first=sys \/Y09 Yk2 b Yof first sys) /\ sourceBase<=w2n bs/\FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\YHZ first bs pl rows n bo arr/\ w2n YG<=w2n bs/\w2n(YE bs)+64<=w2n arr+128/\ initialized_builder_tables first lo buf builder_rows/\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\ 88<=w2n lo/\sourceBase<=w2n lo/\Yn first hp/\w2n buf+64<=w2n hp<=w2n Yy.
Proof.
intros D start Sys Cut U P.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)as M.
destruct(Ycxw input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&At&First&Same&Which&J&W&Key&Hb&Block&Builders).
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
pose proof(Ycy5 b first hdr bs pl rows n bo arr Same W Block Key Hb(Ym5 input ctxt s0 k first _ first D Root(reached_root _ _))J Builders)as Prepared.
destruct(YdtH input ctxt s0 k sys lower D Sys Cut U P)as(b0&top&ws&wslo&hi&base0&r&Site&_&H&Layout&O).
pose proof(YeT start b b0(proj1 M)At Site)as<-.
destruct Layout as(_&_&Front&Early&_&Ws&_&Base&_);destruct W as(_&B&_&_&Rlo&Rend&_).
rewrite B in Base;injection Base as<-;pose proof(proj1 O)as Before.
pose proof(proj1(proj2 Block))as BsKey;destruct Builders as(lo&buf&hp&Earlier&Ptr&Al&Size&Buf&Built).
destruct J as(h&key&log&rec&tab&_&_&_&_&_&_&_&Sep&_).
exists b,first,bs,pl,rows,n,bo,arr,lo,buf,hp;refine(conj At(conj First(conj Same(conj Which(conj _(conj _(conj Prepared(conj _(conj _(conj Built(conj Buf(conj _(conj _(conj Ptr Size))))))))))))));try lia.
change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B.
Qed.
End Qb8X.
Module Qb8Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qd5 Qb8 QdK QaiF QQ Qah QJ QN QT Qac Qab QY Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfS Qad Qae QbU QL5 QLX QLM Qb8X.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QMl.
Definition Yezo {F}(start first:state 64 F)lower lo buf:=YeNr sys_body first first lo buf(strlit "process_message_call") \/ (exists previous,lower=previous+1/\YeOB start first lower lo buf).
Theorem Yezp input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first lo buf,reached QG.entry_call start YaM b/\reached YaM b sys_body first/\ Yj first=Yj b/\(first=sys \/Y09 Yk2 b Yof first sys) /\ initialized_builder_tables first lo buf builder_rows/\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\ sourceBase<=w2n lo/\(exists hp,Yn first hp/\w2n buf+64<=w2n hp<=w2n Yy) /\ forall fin rv,lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->Yezo start first lower lo buf ->exists before last,reached sys_body first Yec before/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\Yj fin=Yj last/\YH9 first lo buf before.
Proof.
intros D start Sys Cut U P.
destruct(Yezn input ctxt s0 k sys lower D Sys Cut U P)as(b&first&bs&pl&rows&n&bo&arr&lo&buf&hp&At&First&Same&Which&Low&Bs&Prepared&Front&Key&Builder&Buf&Lo&BaseLo&H&Size).
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Init:YH9 first lo buf first).
{ split;[exact(path_mapped _ _ _ _ M Root)|split;[reflexivity|split;[intros a _ _;reflexivity|exists hp;split;[exact H|lia]]]]. }
exists b,first,lo,buf;refine(conj At(conj First(conj Same(conj Which(conj Builder(conj Buf(conj BaseLo(conj(ex_intro _ hp(conj H Size))_)))))))).
intros fin rv Time Run[Msg|(prev& -> &Sites)].
- exact(YeO6 input ctxt s0 k first fin lower bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Msg).
- exact(YeOI input ctxt s0 k first fin prev bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Sites).
Qed.
End Qb8Y.
Module Qb8Z.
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
Import QaM Qar Qwt Qav QG QbH Qlc Qaq Qce QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc Qow.
Import alignment.
Import QbU Qe3 Qfd QdD Qdc Qqp QbH QaS.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yezq(p:prog 64):=match p with|Seq(panLang.Call(Some(None,None))f[])_=>bool_decide(f=strlit "incorporate_tx_into_block") |_=>false end.
Lemma Yezr:forallb(YaD Yezq Ynx)(functions guestAst)=true/\ forallb(YaD Yezq Ykd)(functions guestAst)=true/\ forallb(YaD Yezq writer_family)(functions guestAst)=true/\ check_marks[]sys_body=true/\Yg8 sys_body=true/\excludes_site Ynb Yno sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yezs:Yezq Yec=true.
Proof. rewrite system_incorporate_shape;reflexivity. Qed.
Theorem Yezt {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yec s ->lower<=clock s ->YZ s.
Proof.
intros M B U P At Time;destruct Yezr as(W&I&_).
refine(Yld Yezq start s _ lower W I eq_refl eq_refl _ _ _ M B U P Yezs At Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem Yezu {F}(first before:state 64 F)low:code first=Yi ->YaJ low(globals first) ->reached sys_body first Yec before ->YaJ low(globals before).
Proof.
intros C Init At;destruct Yezr as(_&_&Table&Marks&Pure&No).
assert(NoInit:forall q y args,reached sys_body first q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbeE sys_body first low 0).
{ apply(YbeH sys_body first low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbeA sys_body first lower(YlB low)C(Y33 sys_body first low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(YbeA sys_body first 0(YlB low)C(Y33 sys_body first low C NoInit 0 Saved)Yezq Table Init Pure _ _ At Yezs(N.le_0_l _)).
Qed.
End Qb8Z.
Module QEj.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfS Qae QL5 QLX QLM.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8Y Qb8Z QHk QcF Qb5T Qb8T Qa9 QcC Qat Qb5 Qau.
Definition YzB {F}(s:state 64 F):=forall hp ac st,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ac)) ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) ->YaB s hp ac ->YaB s hp st ->builder_indices_apart ac st.
Example system_account_index_name:forallb(Qag.entry_ok(Yag false)Qev.Yht)(functions guestAst)=true/\ keeps_key(Yag false)Qev.Yht sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yezv {F}(s t:state 64 F)lo buf(hp top:word 64)p:code s=Yi ->reached sys_body s p t ->sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->initialized_builder_tables s lo buf builder_rows ->slab_kept lo buf s t ->memaddrs t=memaddrs s ->be t=be s ->w2n hp<=w2n top ->YzB t.
Proof.
intros C At Low Fit Built Keep Dom Byte Grow.
destruct(Yet9 s lo buf hp Low Fit Built)as(ac&st&cut&Na&Ns&Wa&Ws&Ra&Rs&Sa&Ss).
assert(Move:forall r,YaB s hp r ->(forall b n,YV r b n ->w2n lo<=w2n b/\ w2n b+n<=w2n buf) ->YaB t top r).
{ intros r(Base&W&Wide&Live)Span;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a S Cell;pose proof(Span b n S);unfold YD in Cell;apply Keep;lia. }
pose proof(Sa(Yo ac)88(or_introl(conj eq_refl eq_refl)))as LA.
pose proof(Ss(Yo st)88(or_introl(conj eq_refl eq_refl)))as LS.
assert(Ar:YaB t top ac)by(apply(Move ac Ra);intros b n S;pose proof(Sa b n S);lia).
assert(Sr:YaB t top st)by(apply(Move st Rs);intros b n S;pose proof(Ss b n S);lia).
intros h a b Ptr N0 N1 R0 R1.
rewrite(proj2(Yaf _ _(proj1 system_account_index_name)_ _ _ _ C(proj2 system_account_index_name)At)),Na in N0.
rewrite(proj1(YeNf s t p C At)),Ns in N1.
assert(a=ac)by(apply(Yba t h top a ac(YaQ t h a R0)(YaQ t top ac Ar));now injection N0).
assert(b=st)by(apply(Yba t h top b st(YaQ t h b R1)(YaQ t top st Sr));now injection N1).
subst a b;intros x k y l X Y;left;pose proof(Sa x k X);pose proof(Ss y l Y);lia.
Qed.
End QEj.
Module QOH.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QEj Qb8U QBD QZv QVC Qb8T Qat Qb5 Qae Qbv QZ Qau.
Open Scope N_scope.
Lemma YTP {F}(s t:state 64 F):YOA s t ->YrP s t ->YzB s ->YzB t.
Proof.
intros Ac St Old h a b P N M A B;destruct(Ac h a P A N)as(h0&H&R&G);destruct(St h b P M B)as(h1&H1&G1&R1).
unfold Yn in H,H1;rewrite H in H1;injection H1 as<-;exact(Old h0 a b H G G1 R R1).
Qed.
Definition Yru {F}(s:state 64 F)bs:=YzB s/\ Yezh s(load_table(memory s)bs 72).
Lemma Yezw {F}(s t:state 64 F)bs:YrP s t -> (forall h item,Yn t h ->YaB t h item ->Yl t bs 72=Word(Yo item) \/FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo item)) ->forall W,YBC s bs W ->forall b len,YV item b len ->W b len) -> (exists tab,Yl t bs 72=Word tab) ->Yru s bs ->Yru t bs.
Proof.
intros Origin Advance(tab&Cell) (Names&Block).
assert(Transfer:forall h st r,Yn t h ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st)) ->YaB t h st ->YaB t h r ->(Yl t bs 72=Word(Yo r) \/FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo r))) ->builder_indices_apart r st).
{ intros h st r P Name Rs Rr Select;destruct(Origin h st P Name Rs)as(h0&H&N&Ready).
intros b len c k S T.
refine(Advance h r P Rr Select(fun b len=>forall c k,YV st c k ->YU b len c k)_ b len S c k T).
Unshelve. intros p ac Hp A Choice.
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
intros b0 n0 S0 c0 k0 T0;destruct Choice as[C|G];[|exact(Names h0 ac st H G N A Ready b0 n0 c0 k0 S0 T0)].
assert(Eq:Yo ac=load_table(memory s)bs 72)by(change(Yo ac=theWord(Yl s bs 72));now rewrite C).
exact(Block h0 st ac H N Ready A Eq b0 n0 c0 k0 S0 T0). }
split.
- intros h ac st P Na Ns A B;exact(Transfer h st ac P Ns B A(or_intror Na)).
- intros h st r P N B A Eq;apply(Transfer h st r P N B A);left.
change(Yo r=theWord(Yl t bs 72))in Eq;rewrite Cell in Eq;cbn in Eq;now rewrite Eq.
Qed.
End QOH.
Module Qb8a.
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
Import QDG Qat Qa9 Qae Qa0 Qdq QbE QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU Qb8B Qb88 Q5t Qkt Qb8D Qlq Qat Qae Qb8H Qb8I Qb8J Qb86 Qb8L QMF QZv QMP QB5 Qb8Q Qb8V Qb8W QOH QBD Qbv Qb8U.
Lemma Y67 {F}(s:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->exists tab,Yl s bs 72=Word tab.
Proof.
intros(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&Rows&_).
destruct(Ybv s bs _ _ YaL Rows ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&_& (S&_)).
exists(Yo q);exact(proj2 S).
Qed.
Lemma YJu {F}(s t:state 64 F)bs:Yj t=Yj s ->Yru s bs ->Yru t bs.
Proof.
intros E(A&B);split;[exact(YTP s t(YAG s t E)(YCR s t E)A)|].
change(Yezh t(load_table(memory(Yj t))bs 72));rewrite E;exact(Yezk s t _ E B).
Qed.
Theorem Yezx input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->YPR s dir buf ->Yru s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YrP s t/\YPR t dir buf/\ Yru t bs/\ load_table(memory t)tx 40=load_table(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj7 s bs tx msg owns X ->Yj7 t bs tx msg owns Y) /\YOA s t/\YezO t bs Y/\Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YqK block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YCR s t Eq)|]. split;[exact(Yezj s t dir buf Eq Span)|split;[exact(YJu s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>load_table(memory z)tx 40)Eq)|]]].
exists X;split;[auto|];split;[exact(YUu s t bs tx msg owns X Eq)|];split;[exact(YAG s t Eq)|split;[exact(YezP s t bs X Eq Cover)|]];exact(YHb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(YHb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,Yn en h ->YaB en h r ->Yl en bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(Yn(Yj en)hp)in Hp;now rewrite Entry in Hp|change(YaB(Yj en)hp r)in R;now rewrite Entry in R|change(Yl(Yj en)bs 72=Word(Yo r))in S;now rewrite Entry in S]. }
destruct(Yezl en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(Yezj s en dir buf Entry Span)(proj2(YJu s en bs Entry InitialSep))Exec)as(OriginM&SpanM&ApartM&WM&Y&Ext&Reg&Block).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root To),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(YezG en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(YdV en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec)as Am.
pose proof(YezI input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(YezJ input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(Yezm input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YHb fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(Yezj fin before dir buf Next SpanM)RunW ltac:(lia))as(Done&OriginW&SpanW&WW).
assert(SepF:Yru fin bs)by(exact(conj(YTP en fin Am OriginM(proj1(YJu s en bs Entry InitialSep)))ApartM)).
assert(SepW:Yru last bs).
{ apply(Yezw before last bs OriginW);[|exact(Y67 last bs tx msg fence first owns(proj1 Done))|exact(YJu fin before bs Next SepF)].
intros h r P0 R0[B0|N0]W Older.
- destruct(Bw h r P0 R0 B0)as(h0&Ptr&R&B1);exact(Older h0 r Ptr R(or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0&Ptr&R&N1);exact(Older h0 r Ptr R(or_intror N1)). }
split;[exact(YFU s en _(YCR s en Entry) (YFU en fin _ OriginM(YFU fin before _(YCR fin before Next) (YFU before last _ OriginW(YCR last t Exit)))))|].
split;[exact(Yezj last t dir buf Exit SpanW)|split;[exact(YJu last t bs Exit SepW)|split]].
{ change(load_table(memory(Yj t))tx 40=load_table(memory(Yj s))tx 40);rewrite Exit,<-Entry;change(load_table(memory last)tx 40=load_table(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40)Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(Yez5 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me(proj1 Te)(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(YUu s en bs tx msg owns X Entry Cs)Ext Block Exec)as Cf.
apply(YUu last t bs tx msg owns Y Exit).
exact(YezM input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)Y(YUu fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(Yyw s en t(YAG s en Entry)(Yyw en fin t _(Yyw fin before t(YAG fin before Next)(Yyw before last t _(YAG last t Exit))))).
- exact(YezG en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(YdV en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec).
- exact(YezI input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)). }
split.
{ apply(YezP last t bs Y Exit);intros hp r H R S.
destruct(YezJ input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)hp r H R S)as(h0&P0&R0&S0).
exact(YezP fin before bs Y Next Block h0 r P0 R0 S0). }
exact(YHb last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.
End Qb8a.
Module Qb8b.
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
Import Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QeX QdO QavI QatG Qef.
Open Scope N_scope.
Import QaT Qas QeX QbV QaJ Qek QZ Q7I QOQ Qk3 QY3 Qazc Qav8 QeN Qb5 Qaza Qag Qw6 QfO Qlq Qb7h Qa9 QB5.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yag true)YeCq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yezy {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X u dir packet) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->Yd2 z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X z dir packet).
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
pose proof(YeZW start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained)as Next.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd YZB)by(change(List.In cmd(map snd Yqi));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yag flag)YeCq cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(proj1 Next)|].
eapply YeZO;[exact Cat|exact Dom|exact Byte|exact(Yao _ _ vector_index_closed(cmd,u)Code(Ks false)_ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep((Packet&Warm) &Storage&ix&Named&Width&Ready&Safe).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&Msg&Top&_).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(YeZU u tx h old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YeyP start en u z cmd h dir parts records zones rv X packet Body M Base Root(reached_trans _ _ _ _ _ _ Build Here)Storage Dir ltac:(intros key K;destruct(Operand key K);auto)Run)as(top&more&rs&zs&Grow&Step&End&Done).
destruct(YeZL start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top&_parts&_rs&_zs&_&_&_&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
- split;[exact(proj1(YeZN u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End))|].
exact(YeZR u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Warm Keep).
- split;[exact Done|exists ix];split;[rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|split;[exact Width|split]].
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu u z h top _ _ _(table_lanes ix)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros p len a S C;exact(Keep p len a(Safe p len S)C).
+intros p len S;exact(Y1i h _ _ _ _ _ _ _ _(Safe p len S)(proj2(Ydw u h ix p len Ready S))Step).
Qed.
End Qb8b.
Module Qb8c.
Import QBD.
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
Import Qau Qae Qaa Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QdO QavI QatG Qef.
Open Scope N_scope.
Import QaT Qas QaJ Qek QZ Q7I QOQ Qazc Qav8 QeN Qb5 Qaza Qag QfO Qlq Qa9 QB5 QFn Qb8b QMP Qbv.
Theorem Yezz {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X u dir packet) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->YPR u dir buf ->YrP u z/\ YPR z dir buf/\load_table(memory z)tx 40=load_table(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd YZB)by(change(List.In cmd(map snd Yqi));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yag flag)YeCq cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&Storage&ix&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&Max&BT&TF&FM&MF&FP&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(YeZU u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YezY start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand(conj Ready60 Guard))as(top&more&rs&zs&Grow&Step&End&Live&GuardT).
split;[exact(Yezb u z hp top ix H Named Ready60 ltac:(rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named)Live)|].
split.
- apply(YezS z dir buf top ix);[rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top&_parts&_rs&_zs&_&_&_&Keep).
unfold load_table;rewrite(Keep tx 72 _(proj1(proj2 Regions)));[reflexivity|unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
Qed.
End Qb8c.
Module QCP.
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
Import Qae Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaT Qas QcF QcC QeN Qb5.
Import SiteTracker.
Import Qlq Qb86 Qb8a QMP QB5 Qb8Q Qb8V QOH QBD Qbv.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=forall hp st,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) ->YaB s hp st ->forall b len,YV st b len ->X b len.
Lemma Yf00 {F}(s t:state 64 F)(X Y:word 64->N->Prop):YrP s t ->(forall b n,X b n ->Y b n) ->named_storage_index_covered s X ->named_storage_index_covered t Y.
Proof.
intros O Ext Cover hp st H N R b len Seg;destruct(O hp st H N R)as(h&P&G&Live);apply Ext;exact(Cover h st P G Live b len Seg).
Qed.
Import Qb8M Qb7v.
Lemma Yf01 {F}(s:state 64 F)dir buf packet:YezQ s dir buf packet ->named_storage_index_covered s(YSQ s dir buf packet).
Proof.
intros(h&ix&H&Named&Width&Ready&Guard)hp st P N R b len Seg.
assert(st=ix)by(apply(Yba s hp h st ix(YaQ s hp st R)(YaQ s h ix Ready));rewrite Named in N;now injection N).
subst st;exact(proj2(proj2(Guard b len Seg))).
Qed.
Definition YNV {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X u dir packet) /\ YPR u dir buf/\Yru u bs/\w2n buf<=w2n(load_table(memory u)tx 40) /\named_storage_index_covered u X.
Lemma Yf02 {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yj v=Yj u ->YNV u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YNV v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Span&S&Ptr&Cov);split;[exact(YHb u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(Yezj u v dir buf E Span)|split;[exact(YJu u v bs E S)|]]].
split;[change(w2n buf<=w2n(load_table(memory(Yj v))tx 40));now rewrite E|exact(Yf00 u v X X(YCR u v E)(fun _ _ H=>H)Cov)].
Qed.
End QCP.
Module Qb8d.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import QU.
Import finite_map.
Import QaJ Qbh Qab Qau QMF QaR QlC Qat QbE QcC QcF QaT Qbm Qae QZ Qb5 Qb6u QJ QQ QG QzS Qad Qa9 QaQ.
Open Scope N_scope.
Lemma Yf03(base other:word 64)len size(X:word 64->N->Prop):8<=len ->w2n base+len<=dimword 64 ->0<size -> (forall a,YD base len a ->exists b n,X b n/\YD b n a) -> (forall b n,X b n ->YU b n other size) ->YU base len other size.
Proof.
intros Min End Pos Cover Away.
set(x:=N.max(w2n base)(N.min(w2n other)(w2n base+len-8))).
assert(B:w2n(n2w x:word 64)=x)by(rewrite w2n_n2w,N.mod_small;unfold x;lia).
destruct(Cover(n2w x)ltac:(unfold YD;rewrite B;unfold x;lia))as(p&cap&Own&Word).
specialize(Away p cap Own);unfold YD in Word;rewrite B in Word;unfold x in Word;unfold YU in*;lia.
Qed.
Lemma Yf04 {F}(s t:state 64 F)bs tx msg fence first region X hp top r st:Y7 s bs tx msg fence first region ->Yj7 s bs tx msg region X ->Yn s hp ->Ybl s hp r ->Yl s bs 72=Word(Yo r) ->YaB t top st ->Yau X st ->Yau(YV r)st.
Proof.
intros(h&os&fs&ws&P&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_)Cover H R Field Ready Apart.
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ybv s bs _ _ YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&E& (_&Slot) &_).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=r)by(apply(Yba s hp hp q r(proj1(proj1 Gr q J))R);change(Yl s bs 72=Word(Yo q))in Slot;rewrite Field in Slot;now injection Slot);subst q.
destruct R as(L&W&Wide&Live);destruct Ready as(Lt&Wt&Sz&Ct).
intros b n c k Seg Other;destruct(YcE s hp _ _ _ _ Live L Wide b n Seg)as(_&Mn&Fit).
pose proof(Yh1 t top _ _ _ _ Ct Lt Sz c k Other)as(_&Mk&_).
apply(Yf03 b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Apart p len c k O Other)].
intros a Cell;eapply(Cover hp os fs ws H Bl Tr Wa Gr);right;right;right;exists r,b,n;auto.
Qed.
Definition Yf05 {F}(s:state 64 F)row:=forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->Yau(YV row)ix.
Lemma Yf06 {F}(s t:state 64 F)row:Yj t=Yj s ->Yf05 s row ->Yf05 t row.
Proof.
intros E Old h ix P N R;apply(Old h ix);[change(Yn(Yj t)h)in P;now rewrite E in P|change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo ix)))in N;now rewrite E in N|change(YaB(Yj t)h ix)in R;now rewrite E in R].
Qed.
Theorem Yf07 {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X r:mapped initial ->base_addr initial=n2w Parameters.sourceBase ->reached QG.entry_call initial(YhT true)s ->Yn s hp ->alignment.aligned 3 hp ->w2n hp<=w2n Yy ->Parameters.sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->alignment.aligned 3 buf ->Ya s(mlstring.strlit "kb")buf -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall b n,X b n ->YU b n buf 64) ->Yz7 s hp buf X ->Y7 s bs tx msg fence first region ->Yj7 s bs tx msg region X ->Ybl s hp r ->Yl s bs 72=Word(Yo r) ->evaluate(YhT true,s)=(Some(panSem.Return ret),t) ->Yf05 t r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover R Field Run.
destruct(YexO initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)as((top&P&A&Grow&next&Name&Width&Ready&Apart) &_).
intros h ix _ N Ri;assert(ix=next)by(apply(Yba t h top ix next(YaQ t h ix Ri)(YaQ t top next Ready));rewrite Name in N;now injection N).
subst ix;refine(Yf04 s t bs tx msg fence first region X hp top r next Tables Cover H R Field Ready _).
intros b n c k Z Seg;exact(Apart b n c k(or_introl Z)Seg).
Qed.
End Qb8d.
Module Qb8e.
Import QWs.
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
Import Qae Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qbi QaT QbE Qas Qbm QaJ QcF QZ QcC QeN Qb5 QaD.
Import QfO SiteTracker.
Import Qb86 QMF QvS Q0l QSw Qb7s Qa9.
Theorem Yf08 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yc3 s bs tx buf arr msg owns X -> (forall spec,List.In spec(block_rows++[YaL]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)) -> (forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)) -> (forall spec,List.In spec message_access_rows ->Yl t msg(record_offset spec)=Yl s msg(record_offset spec)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall p,((exists os fs ws,List.Forall2(YaU s bs)(block_rows++[YaL])os/\List.Forall2(YaU s tx)tx_rows fs/\List.Forall2(YaU s msg)message_access_rows ws/\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo p))) ->Yl s bs 72<>Word(Yo p) ->YRc s t(Yo p)) -> (forall hp top r q,Yn s hp ->Yn t top ->YaB s hp r ->YaB t top q ->Yl s bs 72=Word(Yo r) ->Yo q=Yo r ->q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->Yc3 t bs tx buf arr msg owns(Ygb s t X).
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Span&Name&Width&Start&Ready&Rest) (_&top&ps&rs&zs&oldt&fresht&it&Pt&Dt&Bt&Tt&Gt&StrongT&RestT) ((Key&TxCoverage) &Buf&Prefix&Index&Cover)Bs Tx Msg NameEq Peer Reloc.
set(Y:=Ygb s t X);assert(Ext:forall b len,X b len ->Y b len)by(intros;now left).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs&mark&ys&E&Slot&_).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
pose proof(Strong mark(in_or_app _ _ _(or_introl Old))(or_introl Old))as R.
pose proof(proj2 Slot)as Field;change(Yl s bs 72=Word(Yo mark))in Field.
destruct(Ybv t bs _ _ YaL Bt Member)as(xs1&qt&ys1&E1&SlotT&_).
assert(OldT:List.In qt oldt)by(rewrite E1;apply in_elt).
pose proof(StrongT qt(in_or_app _ _ _(or_introl OldT))(or_introl OldT))as Rt.
pose proof(proj2 SlotT)as FieldT;change(Yl t bs 72=Word(Yo qt))in FieldT.
pose proof(Bs YaL Member)as Bs72;change(Yl t bs 72=Yl s bs 72)in Bs72.
assert(Eq:Yo qt=Yo mark)by congruence.
assert(CoverMark:forall h q,Ybl t h q ->Yo q=Yo mark ->forall b len,YV q b len ->Y b len).
{ intros h q Q Loc;assert(q=qt)by(apply(Yba t h top q qt Q(YaQ t top qt Rt));congruence).
subst q;exact(Yeyb s t hp top X mark qt H Pt Rt Eq(Reloc hp top mark qt H Pt R Rt Field Eq)(Index hp mark H R(or_introl Field))). }
destruct(YBr s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
assert(Class:forall p q h,(List.In p((os++fs)++ws) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo p))) ->Ybl s hp p ->Ybl t h q ->Yo q=Yo p ->q=p \/forall b len,YV q b len ->Y b len).
{ intros p q h Track P Q Loc;destruct(classical_dec(Yo p=Yo mark))as[Same|Diff].
- right;apply(CoverMark h q Q);congruence.
- left;apply(YIe s t hp h p q P Q Loc);apply Peer;[destruct Track as[J|N];[left;exists os,fs,ws;auto|now right]|congruence]. }
assert(Ct:Yj7 t bs tx msg owns Y)by(exact(Yez3 s t bs tx msg owns hp os fs ws X Y H Bl Tr Wa Gr Cover Ext Bs Tx Msg(fun p q h J _ Q Eq=>Class p q h(or_introl J)(proj1(proj1 Gr p J))Q Eq))).
refine(conj(conj(Ext _ _ Key)_)(conj(Ext _ _ Buf)(conj(Ext _ _ Prefix)(conj _ Ct)))).
- intros h q Ph Q FieldHere;set(sp:=Build_record_table 40 52 56 8);assert(InS:List.In sp tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ sp Tr InS)as(us&p&vs&Ex&Fs&_).
assert(J:List.In p((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Ex;apply in_elt).
pose proof(proj1(proj1 Gr p J))as P;pose proof(proj2 Fs)as F0;change(Yl s tx 40=Word(Yo p))in F0.
pose proof(Tx sp InS)as Same;change(Yl t tx 40=Yl s tx 40)in Same.
destruct(Class p q h(or_introl J)P Q ltac:(congruence))as[->|New];[intros b len I;apply Ext;exact(TxCoverage hp p H P F0 b len I)|exact New].
- intros h q Ph Q[Post|Post].
+apply(CoverMark h q(YaQ t h q Q));congruence.
+assert(EqI:Yo q=Yo ix)by(rewrite NameEq,Name in Post;now injection Post).
destruct(Class ix q h(or_intror Name)(YaQ s hp ix Ready)(YaQ t h q Q)EqI)as[->|New];[intros b len I;apply Ext;exact(Index hp ix H Ready(or_intror Name)b len I)|exact New].
Qed.
End Qb8e.
Module Qb8f.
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
Import Qae Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qbi QaT Qas Qbm QcF QZ QcC QeN Qb5 QaD.
Import QfO SiteTracker.
Import Qb86 QvS Q0l QSw Qb7s Qa9 Qb8e QasG.
Theorem Yf09 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yc3 s bs tx buf arr msg owns X -> (forall spec,List.In spec(block_rows++[YaL]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)) -> (forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)) -> (forall spec,List.In spec message_access_rows ->Yl t msg(record_offset spec)=Yl s msg(record_offset spec)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall p,((exists os fs ws,List.Forall2(YaU s bs)(block_rows++[YaL])os/\List.Forall2(YaU s tx)tx_rows fs/\List.Forall2(YaU s msg)message_access_rows ws/\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo p))) ->Yl s bs 72<>Word(Yo p) ->YRc s t(Yo p)) ->Yn s cap ->Ypu s cap bo output bs row -> (exists top q,Yn t top/\Yo q=Yo row/\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\Ypu t top bo output bs q) ->Yc3 t bs tx buf arr msg owns(Ygb s t X).
Proof.
intros S T W Bs Tx Msg Name Peer H Row(top&new&Pt&Addr&Loc&Ret).
apply(Yf08 s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X S T W Bs Tx Msg Name Peer).
intros hp h r q Hr Hq Ri Qi Field E.
assert(hp=cap)by(unfold Yn in H,Hr;rewrite H in Hr;now injection Hr);subst hp.
destruct Row as(_& (_&Field0) &_&_&_&Ready&_).
assert(r=row)by(apply(Yba s cap cap r row(YaQ s cap r Ri)Ready);congruence);subst r.
destruct Ret as(_&_&_&_&_&ReadyT&_).
assert(q=new)by(apply(Yba t h top q new(YaQ t h q Qi)ReadyT);congruence);now subst q.
Qed.
End Qb8f.
Module Qb8g.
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
Import Qau Qae Qaa Qat QaQ QQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qbi QaT Qas Qbm QZ QeN Qb5 QaD.
Import QfO SiteTracker.
Import Qb86 QvS Q0l Qa9 Qev QlC Qdq Qb8f QasG Qb7s Qag.
Definition Yf0A {F}(s:state 64 F)bs tx msg b len:Prop:= (b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/exists p,b=Yo p/\len=88/\Yl s bs 72<>Word b/\ ((exists os fs ws,List.Forall2(YaU s bs)(block_rows++[YaL])os/\ List.Forall2(YaU s tx)tx_rows fs/\List.Forall2(YaU s msg)message_access_rows ws/\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(Yag false)=Some(ValWord b)).
Local Example storage_index_keeps_account_index:forallb(Qag.entry_ok(Yag false)Yht)(functions guestAst)=true/\ keeps_key(Yag false)Yht(Yh guestFn_idx_start_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf0B {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output rv:mapped s ->evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return rv),t) ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yc3 s bs tx buf arr msg owns X ->Ycf(Yf0A s bs tx msg)s t ->Yn s cap ->Ypu s cap bo output bs row -> (exists top q,Yn t top/\Yo q=Yo row/\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\Ypu t top bo output bs q) ->Yc3 t bs tx buf arr msg owns(Ygb s t X).
Proof.
intros M Run S T W Keep H Row Ret.
pose proof(proj1 S)as(h&os&fs&ws&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
assert(Word:forall p len off,Yf0A s bs tx msg p len ->off+8<=len ->w2n p+len<=dimword 64 ->Yl t p off=Yl s p off).
{ intros p len off Reg Bound Fit;unfold Yl;apply(Keep p len _ Reg);unfold YD;rewrite Yq by lia;lia. }
eapply(Yf09 s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output S T W);try eassumption.
- intros spec J;apply(Word bs 80);[left;auto| |pose proof(w2n_lt tx);lia].
apply in_app_or in J as[J|[<-|[]]];[exact(YjB _ _ block_rows_checked _ J)|reflexivity].
- intros spec J;apply(Word tx 72);[right;left;auto| |pose proof(w2n_lt fence);lia].
unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate||reflexivity.
- intros spec J;apply(Word msg 176);[right;right;left;auto| |pose proof(w2n_lt first);lia].
destruct J as[<-|[<-|[]]];vm_compute;discriminate||reflexivity.
- destruct storage_index_keeps_account_index as(Closed&AtKey);exact(Yao _ _ Closed(_,s)(proj1 M)AtKey _ _ Run).
- intros p Track Apart a C;apply(Keep(Yo p)88 a);[right;right;right;exists p;auto|exact C].
Qed.
End Qb8g.
Module Qb8h.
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
Import QaT QbE Qas Qbm QcF QZ QcC QeN Qb5.
Import QfO SiteTracker.
Import Qb86 Q0l Qa9 QlC Qb8g QZv.
Lemma Yf0C {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->Ycf(Yf0A s bs tx msg)s t ->YOA s t.
Proof.
intros(_&hp&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Span&Name&Width&Start&Ready&_)Names Keep h q P R N.
rewrite Names,Name in N;injection N as Eq.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Bl Member)as(xs&mark&ys&E&Slot&W&Str).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
assert(Im:List.In mark(old++fresh))by(apply in_or_app;now left).
assert(Away:Yl s bs 72<>Word(Yo ix)).
{ intro Bad;pose proof(proj2 Slot)as Field;change(Yl s bs 72=Word(Yo mark))in Field.
assert(mark=ix)by(apply(Yba s hp hp mark ix(proj1(proj1 G mark Im))(YaQ s hp ix Ready));congruence).
subst mark;change(Yaw ix=20)in W;lia. }
assert(Q:q=ix).
{ apply(YIe s t hp h ix q(YaQ s hp ix Ready)(YaQ t h q R));[congruence|].
intros a C;apply(Keep(Yo ix)88 a);[right;right;right;exists ix;auto 8|exact C]. }
subst q;exists hp;auto.
Qed.
End Qb8h.
Module Qb8i.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qb8d QOH Qb8T QZv QaJ QcF QcC Qat QZ Qae Qb5 Qa9.
Open Scope N_scope.
Theorem Yf0D {F}(s t:state 64 F)bs hp top ix next old q:Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->Yl s bs 72=Word(Yo old) ->YaB s hp old ->FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo next)) ->YaB t top next ->Yo next=Yo ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->Yl t bs 72=Word(Yo q) ->Ybl t top q -> (q=old \/Yf05 t q) ->YOA s t ->Yru s bs ->Yru t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class A(Pair&Block).
assert(Identify:forall h st,FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st)) ->YaB t h st ->st=next).
{ intros h st N R;apply(Yba t h top st next(YaQ t h st R)(YaQ t top next Rnext));rewrite Nt in N;now injection N. }
split.
- intros h a st H Na Ns Ra Rs;rewrite(Identify h st Ns Rs).
destruct(A h a H Ra Na)as(h0&P0&Ra0&Na0);unfold Yn in P0,P;rewrite P in P0;injection P0 as<-.
apply Yezf;apply(Yezg s t hp top ix a next Ra0 Rnext Loc Move).
exact(Yezf a ix(Pair hp a ix P Na0 Nx Ra0 Rx)).
- intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(Yo r=theWord(Yl t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(Yba t h top r q(YaQ t h r Rr)Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite<-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply Yezf;apply(Yezg s t hp top ix old next Rold Rnext Loc Move).
apply Yezf;apply(Block hp ix old P Nx Rx Rold);change(Yo old=theWord(Yl s bs 72));now rewrite Read.
Qed.
End Qb8i.
Module Qya.
Import QWs.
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
Import Qau Qae Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaT QbE Qas Qbm QZ QcC QeN Qb5.
Import SiteTracker.
Import Qlq Qb86 QvS Q0l QSw QCP QBD QOH Qb8a Qb8i QB5 Qb8Q QlC.
Definition YWv {F}(s:state 64 F)(bs:word 64):=forall h ix,Yn s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s h ix ->w2n bs<=w2n(Yo ix).
Definition Yj9 {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=Yd2 s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) /\ named_storage_index_covered s X/\Yru s bs/\YWv s bs.
Lemma Yf0E {F}(s t:state 64 F)bs:YrP s t ->YWv s bs ->YWv t bs.
Proof. intros Orig Bound h ix P N R;destruct(Orig h ix P N R)as(h0&H&G&Ready);exact(Bound h0 ix H G Ready). Qed.
Lemma YYZ {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yj t=Yj s ->Yj9 s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yj9 t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Cov&Sep&Floor);pose proof(YCR s t E)as O.
exact(conj(YHb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)(conj(Yf00 s t X X O(fun _ _ A=>A)Cov)(conj(YJu s t bs E Sep)(Yf0E s t bs O Floor)))).
Qed.
Theorem Yf0F {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yj9 s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yd2 t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X t dir packet) ->Yc3 s bs tx buf arr msg owns X ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->Ycf X s t ->Yj9 t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Initial&Cov&Sep0&Floor0)Done(_&Buf&Prefix&Index&Cover)Nt Nf Keep.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
assert(Origin:YrP s t).
{ intros top q P N R;rewrite Nt,Nx in N;injection N as Eq.
assert(q=st)by(apply(YIe s t hp top st q(YaQ s hp st Rst)(YaQ t top q R));[congruence|intros a C;exact(Keep _ _ a(Cov hp st H Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C)]).
subst q;exists hp;auto. }
refine(conj Done(conj(Yf00 s t X X Origin(fun _ _ A=>A)Cov)(conj _(Yf0E s t bs Origin Floor0)))).
apply(Yezw s t bs Origin);[|exact(Y67 t bs tx msg fence first owns(proj1 Done))|exact Sep0].
destruct(YBr s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Warm&Gr&Recover).
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs&row&ys&Er&Bound&_).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:YaB s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
intros top q P R Select W CW;refine(Yez0 s t hp bs row ix W H Rdy Ready(proj2 Bound)Name _ Nf _ _ CW top q P R Select).
- unfold Yl;destruct(Cover hp os fs ws H Bl Tr Warm Gr(bs+n2w 72)%w ltac:(left;unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia))as(b&len&O&C);exact(Keep b len _ O C).
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _(or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _(or_introl(conj eq_refl eq_refl)))C).
Qed.
End Qya.
Module Qyq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qad QcC QlC Qau QaT Qab Qb5 QaJ Qae Qya QWs Q0l QcF Qpl QeR QvS Qnr Qbi Qa0 Qbm Qat QZ Qaa.
  Definition Yjp {F}(s:state 64 F)(bs tx buf arr:word 64):=forall hp old fresh ix,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh -> (forall r,List.In r(old++fresh) ->Ybl s hp r) ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->w2n arr+128<=w2n(Yo ix) /\Yau(YPu bs tx(old++fresh))ix/\ Yau(fun b len=>b=buf/\len=64)ix.
Lemma YKS {F}(s t:state 64 F)bs tx buf arr:Yj t=Yj s ->Yjp s bs tx buf arr ->Yjp t bs tx buf arr.
Proof.
intros E P hp old fresh ix H B T R G I.
change(Yn(Yj t)hp)in H;change(List.Forall2(YaU(Yj t)bs)(block_rows++[YaL])old)in B;change(List.Forall2(YaU(Yj t)tx)tx_rows fresh)in T;change(FLOOKUP(globals(Yj t))(Yag true)=Some(ValWord(Yo ix)))in G;change(YaB(Yj t)hp ix)in I;rewrite E in H,B,T,G,I.
assert(Dom:memaddrs s=memaddrs t)by(exact(f_equal(fun z=>memaddrs z)(eq_sym E))||(change(memaddrs(Yj s)=memaddrs(Yj t));now rewrite E)).
assert(Be:be s=be t)by(change(be(Yj s)=be(Yj t));now rewrite E).
assert(Mem:memory s=memory t)by(change(memory(Yj s)=memory(Yj t));now rewrite E).
refine(P hp old fresh ix H B T _ G I).
intros r In;destruct(R r In)as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ymt t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.
Lemma YtW {F}(s:state 64 F)h1 h2 base specs xs ys:List.Forall2(YaU s base)specs xs ->List.Forall2(YaU s base)specs ys -> (forall r,List.In r xs ->Ybl s h1 r) ->(forall r,List.In r ys ->Ybl s h2 r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaU s base spec ?peer|-_=>assert(E:r=peer)by(apply(Yba s h1 h2 r peer(Rx r(or_introl eq_refl))(Ry peer(or_introl eq_refl)));destruct Bound as((_&A) &_);destruct Other as((_&B) &_);unfold Yl in A,B;congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Lemma Y6r {F}(s t:state 64 F)base specs xs(len:N):memaddrs t=memaddrs s ->w2n base+len<dimword 64 ->(forall spec,List.In spec specs ->record_offset spec+8<=len) -> (forall a,YD base len a ->memory t a=memory s a) ->List.Forall2(YaU s base)specs xs ->List.Forall2(YaU t base)specs xs.
Proof.
intros D Fit Off K X;induction X as[|spec r rest xs((M&G) &W)X IH];constructor.
- split;[split;[now rewrite D|]|exact W].
unfold Yl in*;rewrite K;[exact G|].
pose proof(Off spec(or_introl eq_refl));unfold YD;rewrite Yq by lia;lia.
- apply IH;intros q I;apply Off;now right.
Qed.
Lemma Yf0G:forall spec,List.In spec(block_rows++[YaL]) ->record_offset spec+8<=80.
Proof. intros spec I;cbn[block_rows YaL List.app List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
Lemma Yf0H:forall spec,List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
  Theorem Yf0I {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:memaddrs v=memaddrs u ->be v=be u ->Ycf X u v ->Yj9 u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yc3 u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->Yjp u bs tx buf arr ->Yjp v bs tx buf arr.
Proof.
intros D Be Keep(Initial&Cov&_&_)(_&_&_&_&Cover)Nt P hp' old' fresh' ix H' B' T' R' G' I'.
destruct Initial as(Runtime&hu&parts&records&zones&o0&f0&ix0&Hu&Dir&B0&T0&G0&Strong&Span&Name&Width&Start&Ready&Rest).
destruct Rest as(_&_&_&_&_&_& (_&_&st&Nx&Size&Rst&Cst) &_).
  assert(Eix:ix=st).
{ apply(YIe u v hu hp' st ix(YaQ u hu st Rst)(YaQ v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C). }
subst ix.
  destruct(YBr u bs tx msg fence first hu owns Runtime Hu)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
pose proof Runtime as(h1&o1&f1&w1&Ph1&_&Max&BsFit&TxFit&FM&MF&FH&_).
unfold Yn in Ph1,Hu;rewrite Hu in Ph1;injection Ph1 as<-.
assert(LCell:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a L;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a L)as(b&n&Xb&C);exact(Keep b n a Xb C). }
assert(Bv:List.Forall2(YaU v bs)(block_rows++[YaL])os).
{ refine(Y6r u v bs _ os 80 D _ Yf0G _ Bl);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(YaU v tx)tx_rows fs).
{ refine(Y6r u v tx _ fs 72 D _ Yf0H _ Tr);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->Ybl v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L&W&Wide&Content) &_).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ymt u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(YtW v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(YtW v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.
End Qyq.
Module Qb8j.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qb57 Qyq QcC QcF Qat Qbi Qa0 Qbm QaJ Qae Qc2 QbO.
  Theorem Yf0J {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:YesJ s bs pl rows n bo arr tx log region buf segments records zones -> (exists hp old fresh,Yn s hp/\List.Forall2(YaU s bs)(block_rows++[YaL])old/\ List.Forall2(YaU s tx)tx_rows fresh/\Yeq s hp(YdP(YbE bs pl rows n log bo arr region tx)tx)(old++fresh)) ->Yjp s bs tx buf arr.
Proof.
intros Sep(hp&old&fresh&H&B&T&G)hp' old' fresh' ix H' B' T' R' G' I'.
assert(hp'=hp)by(unfold Yn in H,H';rewrite H in H';now injection H');subst hp'.
destruct(Sep hp old fresh H B T G)as(r&Name&_&S1&Ready&S2&S3&_).
assert(ix=r).
{ apply(Yba s hp hp ix r(YaQ s hp ix I')(YaQ s hp r Ready));rewrite Name in G';now injection G'. }
subst ix.
assert(Rd:forall q,List.In q(old++fresh) ->Ybl s hp q)by(intros q Iq;exact(YaQ s hp q(proj1(proj1 G q Iq)))).
assert(old'=old).
{ apply(YtW s hp hp bs _ old' old B' B);[intros q Iq;apply R';apply List.in_or_app;now left|intros q Iq;apply Rd;apply List.in_or_app;now left]. }
assert(fresh'=fresh).
{ apply(YtW s hp hp tx _ fresh' fresh T' T);[intros q Iq;apply R';apply List.in_or_app;now right|intros q Iq;apply Rd;apply List.in_or_app;now right]. }
subst old' fresh';exact(conj S1(conj S2 S3)).
Qed.
End Qb8j.
Module Qb8k.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qad QcC Qau QaT Qab Qb5 QaJ Qae Q0l QcF Qpl QeR Qbi Qa0 Qbm Qat.
Import Qbh Qyq QaR QBX Qb8j Qb6F Qas Qa9.
  Definition Yf0K {F}(s:state 64 F)bs tx buf arr(fence:word 64):Prop:=Yjp s bs tx buf arr/\ exists hp ix,Yn s hp/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) /\ YaB s hp ix/\ forall b len,YV ix b len ->w2n b+len<=w2n fence.
Definition YDm {F}bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):Prop:=Y7 s bs tx msg fence first owns/\ YFP s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ Yf0K s bs tx buf arr fence.
Lemma Yf0L {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:YWP bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s.
Proof.
intros(Owned&hc&parts&records&zones&Dir&Snap& (Acc&Stor&Apart) &Floors&Bound&Regions& (Reads&Upper)).
split;[now apply Yzj|].
split.
- apply YeDp;exists hc,parts,records,zones.
exact(conj Dir(conj Snap(conj Acc(conj Floors(conj Bound(conj Regions Reads)))))).
- destruct Snap as(os&fs&B&T&G&_).
split;[exact(Yf0J s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones Stor(ex_intro _ hc(ex_intro _ os(ex_intro _ fs(conj(proj1 Dir)(conj B(conj T G)))))))|].
destruct(Stor hc os fs(proj1 Dir)B T G)as(ix&Name&_&_&Ready&_).
exists hc,ix;exact(conj(proj1 Dir)(conj Name(conj Ready(Upper ix Name Ready)))).
Qed.
Lemma Yf0M {F}(u v:state 64 F)bs tx buf arr msg fence first owns:Y7 u bs tx msg fence first owns ->Yf0K u bs tx buf arr fence ->memaddrs v=memaddrs u ->be v=be u -> (forall h,Yn u h ->Yn v h) ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) -> (forall h,Yn u h ->forall a,w2n a+8<=w2n h -> (w2n a+8<=w2n msg+176 \/exists b len,YD b len a/\ forall c k,owns c k ->YU c k b len) ->memory v a=memory u a) ->Yf0K v bs tx buf arr fence.
Proof.
intros(hu&os&fs&ws&Hu&Al&Max&BsFit&TxFit&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_) (P&h&st&H&Nx&Rst&Upper)D Be Hp Nt Keep.
assert(h=hu)by(unfold Yn in H,Hu;rewrite Hu in H;now injection H);subst h.
specialize(Keep hu Hu).
assert(RstV:YaB v hu st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu u v hu hu _ _ _(table_lanes st)_ Live(N.le_refl _)W eq_refl D Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold YD in C;apply Keep;[lia|left;lia]. }
split;[|exists hu,st;rewrite Nt;exact(conj(Hp hu Hu)(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st).
{ apply(Yba v hp' hu ix st(YaQ v hp' ix I')(YaQ v hu st RstV)).
rewrite Nt,Nx in G';now injection G'. }
subst ix.
assert(LCell:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Keep;unfold YD in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcE u hu _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- right;exists b,size;split;[exact Cell|intros c k O;exact(proj2(proj1 Gr r I)c k b size O Seg)]. }
assert(Bv:List.Forall2(YaU v bs)(block_rows++[YaL])os).
{ refine(Y6r u v bs _ os 80 D _ Yf0G _ Bl);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(YaU v tx)tx_rows fs).
{ refine(Y6r u v tx _ fs 72 D _ Yf0H _ Tr);[pose proof(w2n_lt Yy);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->Ybl v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L&W&Wide&Content) &_).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ymt u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(YtW v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(YtW v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.
Import QEH.
Lemma Yf0N {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:Yj t=Yj s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros E(T&C&S).
destruct(YeG8 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E(conj T C))as(T' &C').
split;[exact T'|split;[exact C'|]].
apply(Yf0M s t bs tx buf arr msg fence first owns T S).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros h H;change(Yn(Yj t)h);now rewrite E.
- exact(f_equal(fun z=>FLOOKUP(globals z)(Yag true))E).
- intros h H a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qb8k.
Module Qb8l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaD Qby QQ ProtectedGlobal Qae.
Import Qas QtD Qzh QaR QBX.
Theorem Yf0O {F}(s t:state 64 F)(top:word 64)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:mapped s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Yn s top -> (forall a,w2n a+8<=w2n top ->memory t a=memory s a) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Y7 s bs tx msg fence first owns ->YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Y7 t bs tx msg fence first owns/\YFP t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M D Byte Keys Htop Words Cover Tables Cat.
pose proof Tables as(hp&os&fs&ws&Hp&Al&Max&BsT&TF&FM&MT&TH&_&_&_&_&_&_&_&Bounds).
assert(E:top=hp)by(unfold Yn in Htop,Hp;rewrite Hp in Htop;injection Htop as E;exact(eq_sym E)). subst top. rename Words into Old.
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Hp).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;right;now left).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;right;right;now left).
split.
- exact(YHm s t bs tx msg fence first hp hp owns Tables Hp Ptr Al(conj(N.le_refl _)Max)B T D Byte Old).
- apply(Yeb9 s t bs pl rows n bo arr tx log buf cell dir floor ceiling hp hp M Cat Hp Ptr(N.le_refl _)ltac:(lia)BsT);try assumption.
*apply Keys;right;right;right;now left.
*apply Keys;right;right;right;right;now left.
Qed.
End Qb8l.
Module Qb8m.
Import Qb6A Qno Qb6B Qb63 QaE.
Import Parameters.
Import Qlx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdz QAA QKF Qm2 QsM FrameIterationWork QU QZ QaD Qas Qb5 Qae Qag Qab QN QJ Qaf QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb6C Qac Qb4 QoP QHk Qev Qag QKF QAA QaF FrameIterationWork QaH.
Local Example dispatch_keeps_storage_name:keeps_key(Yag true)Yht Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb4 Qm2 QZ Qb6i QdB QnJ Qaa Qwm Qb8k QaR Qb8l Qb6J.
  Theorem Yf0P {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log buf cell directory floor msg fence first owns address lo(Q:state 64 F->Prop):let G:=YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in let Live:=Yh2 bs pl rows n bo arr tx log buf address msg fence first lo in let Exit:=Yeuf bs pl rows n bo arr tx log buf address msg fence first lo in sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Live s -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->G s ->Q s ->Ycs s -> (forall x y,memory y=memory x ->Q x ->Q y) -> (forall x y hp,reached driver s Yz x ->evaluate(Yz,x)=(None,y) ->Yn x hp -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->Q x ->Q y) -> (forall x y,reached driver s Ybo x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->lower<=clock y ->Yeum s x y ->~Yev3 x ->G x ->Ycs x ->Q x ->Live x ->((G y/\Q y) /\Exit y) /\(Ya y(strlit "go")(n2w 0) \/Ycs y/\Live y)) -> (forall x y(op:word 8),reached driver s Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye6 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->G x ->Ycs x ->Q x ->Live x ->(G y/\Q y) /\Ycs y/\(~YeuU x ->Live y)) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(G t/\Q t) /\Exit t.
Proof.
intros G Live Result Low Before After Addr LS Cover M Start QS Stack QM QH Finish Dispatch Run Cut.
apply(Yeuo s t rv lower(fun u=>G u/\Q u)Live Result(YzM bs pl rows n bo arr tx log buf address msg fence first lo) (Yeug bs pl rows n bo arr tx log buf address msg fence first lo) (fun _ L=>or_introl L)M(conj(conj(conj Start QS)Stack)LS));[| | | | | |exact Run|exact Cut].
- intros x y Frame(Gx&Qx);split;[exact(Yf0N x y bs pl rows n bo arr tx log buf cell directory msg fence first floor owns Frame Gx)|].
apply(QM x y);[change(memory(Yj y)=memory(Yj x));now rewrite Frame|exact Qx].
- intros x(((hp&os&fs&ws&H&A&Max&_) &_) &_);exists hp;auto.
- intros x y hp At E H Keys Words((Tables&Catalog) &Qx).
split;[|exact(QH x y hp At E H Words(conj Tables Catalog)Qx)].
pose proof Tables as(h&os&fs&ws&Ptr&A&Max&_).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Catalog as(C&St).
destruct(Yf0O x y hp bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns Mx Dom Byte Keys H Words Cover Tables C)as(T' &C').
split;[exact T'|split;[exact C'|]].
apply(Yf0M x y bs tx buf arr msg fence first owns Tables St Dom Byte).
+intros p P;unfold Yn;rewrite Keys by(cbn;tauto);exact P.
+exact(Yao _ _(proj1 system_keeps_builder_globals)(Yz,x)(proj1 Mx)dispatch_keeps_storage_name _ _ E).
+intros p P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as<-;exact(Words a L).
- intros x y At Done E Time Origin(((Gx&Qx) &Sx) &Lx).
destruct(classic(Yev3 x))as[(Kind&Epi)|Other].
+assert(Frame:forall ep,evaluate(Qdz.epilogue_call,x)=(None,ep) ->Yj ep=Yj x).
{ intros ep;destruct Epi as[Clean|(w&Snap&Count)];[exact(YdCm x ep(YN _ _(proj1 M)_ _ At)Clean)|exact(YdD1 x ep w(YN _ _(proj1 M)_ _ At)Snap Count)]. }
destruct(Yeup x y Done Frame Kind E)as(ep&Same&Exit).
split;[|left;exact(YbMy ep y Exit)].
assert(Ry:Result y).
{ right;exists ep,y;split;[change(mapped(Yj ep));rewrite Same;exact(path_mapped _ _ _ _ M At)|].
exact(conj(YzM bs pl rows n bo arr tx log buf address msg fence first lo x ep Same Lx)(conj Exit eq_refl)). }
split;[|exact Ry]. destruct Gx as(T&C&St).
destruct(Yev2 x y bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns(path_mapped _ _ _ _ M At)T C Done Frame Kind E)as(T' &C' &Mem).
split;[|exact(QM x y Mem Qx)].
split;[exact T'|split;[exact C'|]].
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Me:mapped ep)by(change(mapped(Yj ep));rewrite Same;exact(path_mapped _ _ _ _ M At)).
assert(K:forall k,keeps_key k(fun _=>false)YoO=true ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Key;rewrite<-(f_equal(fun st=>FLOOKUP(globals st)k)Same:FLOOKUP(globals ep)k=FLOOKUP(globals x)k).
refine(Yao k(fun _=>false)_(YoO,ep)(proj1 Me)Key _ _ Exit).
apply forallb_forall;intros item _;reflexivity. }
apply(Yf0M x y bs tx buf arr msg fence first owns T St Dom Byte).
*intros h H;unfold Yn;rewrite K by reflexivity;exact H.
*apply K;reflexivity.
*intros h H a _ _;now rewrite Mem.
+destruct(Finish x y At Done E Time Origin Other Gx Sx Qx Lx)as((Gy&Ry) &Next).
split;[exact(conj Gy Ry)|destruct Next as[Stop|(Sy&Ly)];[now left|right;exact(conj(conj Gy Sy)Ly)]].
- intros x y op At Fetch Open E Time(((Gx&Qx) &Sx) &Lx).
destruct(Dispatch x y op At Fetch Open E Time Gx Sx Qx Lx)as(GQ&Sy&Next).
split;[exact(conj GQ Sy)|].
exact(Yeui bs pl rows n bo arr tx log buf address msg fence first lo Before After x y(path_mapped _ _ _ _ M At)E Lx Next).
- intros x y op At Fetch Priced E Time(((Gx&Qx) &Sx) &Lx).
exact(Yeul x y bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After(path_mapped _ _ _ _ M At)Fetch E(proj1 Gx)Sx Lx(fun _ No=>False_rect _(No Priced))).
Qed.
Definition Ysm {F} msg tx(s:state 64 F):Prop:=YbF s msg/\Yb7 s tx.
Lemma Y8f {F} msg tx(x y:state 64 F):memory y=memory x ->Ysm msg tx x ->Ysm msg tx y.
Proof.
unfold Ysm,YbF,Yb7,Yl;intros E;now rewrite E.
Qed.
Lemma Yf0Q {F}(x y:state 64 F)bs tx msg fence first owns hp:Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Y7 x bs tx msg fence first owns ->Ysm msg tx x ->Ysm msg tx y.
Proof.
intros Hp Keep(h&_&_&_&H&_&_&_&Tx&Fence&Msg&Bound&_)(Warm&Fields).
pose proof(eq_trans(eq_sym Hp)H)as Eq;injection Eq as<-.
pose proof(w2n_lt hp).
split.
- apply(Ysb x y msg ltac:(lia));[intros a[_ End];apply Keep;lia|exact Warm].
- apply(Yic x y tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply Keep;rewrite Yq by lia;lia.
Qed.
End Qb8m.
Module Q1J.
Import QaR Qad.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QaG Qai QY Qab QaH QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 QaG Qcb Qb9 QaD Qae Q1X.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qawj QfA Qb3 QbO.
Definition Yf0R {F} pl bo(x y:state 64 F):Prop:=forall a,Yf6 pl bo a ->memory y a=memory x a.
Definition Yf0S {F}(sys:state 64 F)lower pl bo:Prop:=forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Yf0R pl bo s t.
Lemma Yf0T {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:Y7 s bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->Yn s hp ->forall a,Yf6 pl bo a ->w2n a+8<=w2n hp.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit)Hp a Early.
pose proof(eq_trans(eq_sym Hp)Ptr)as Eq;injection Eq as<-.
assert(C:forall b len,YbE bs pl rows n log bo arr(builder buf)tx b len ->w2n b+len<=w2n hp).
{ intros b len H;apply(proj2(proj2(Limit b len(or_introl(or_introl(or_introl H)))))). }
pose proof(C pl 64 ltac:(right;left;auto))as P.
pose proof(C bo 72 ltac:(right;right;right;left;left;right;left;auto))as B.
pose proof(w2n_lt hp).
destruct(YvX bs pl rows n log bo arr(builder buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&R& (_&End)).
pose proof(C b len R);lia.
Qed.
Theorem Yf0U input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv head last ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->Yf0R pl bo head last ->Yf0S sys lower pl bo.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Drive Kept ready t child At Ev Call Cut.
destruct(YeG5 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child D Beacon Enter Frame Out Sys U P Time Run Prior Cell At Ev Call Cut)as(x&y&r&Site&E&Back& (tx&log&buf&dir&floor&msg&fence&first&packet&stop&Tables&Cat) &Words).
assert(x=head)by(exact(YYb sys x head(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Sys)) (reached_trans _ _ _ _ _ _ At Site)Scope));subst x.
rewrite Drive in E;injection E as _<-.
pose proof Tables as(hp&_&_&_&Ptr&_&Top&_).
change(w2n Yy)with scratchStart in Top.
intros a H;pose proof(Yf0T head bs pl rows n bo arr tx log buf msg fence first packet stop hp(Yzj head bs tx msg fence first _ Tables)Ptr a H).
change(memory(Yj t)a=memory ready a);rewrite Back.
exact(eq_trans(Kept a H)(Words a ltac:(lia))).
Qed.
End Q1J.
Module Qb8n.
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
Import alignment.
Import QT QN Qae Qad QcB QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag Qav Qqp Qdc Qce QaS QbH Qaq ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG QZl Qab Qaxc.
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
Import QiB QaM QaX Qa2 Qa7 Qar Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX QaB QaS Qbq Qg2 QtU Qpy QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QaS ProtectedGlobal.
Import Qac QaNc QaCj QxW Qdc QcB Qlc QfX QuS Qahz.
Import alignment.
Import QkH Qaxd Qahz.
Example target_startup_checks:forallb(YaD Ywn Y5C)(functions guestAst)=true/\ forallb(YaD Ywn writer_family)(functions guestAst)=true/\ forallb(entry_ok YeE YeJH)(functions guestAst)=true/\keeps_key YeE YeJH YGq=true/\ excludes_site YcFk YcFj YGq=true/\check_marks[]YGq=true/\Yg8 YGq=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yf0V {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YT6,s)=(None,t) ->reached YGq t p u ->Ywn p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeJJ s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct target_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Yom YGq t(w2n key+128)Ct _ Ywn Obs Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaR _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Local Lemma Yf0W(p q:prog 64):Ywn(Seq p q)=Ywn(Seq p Skip).
Proof. destruct p;reflexivity. Qed.
Lemma target_action_before {F} p q(e u:state 64 F)target:code e=Yi ->Ywn(Seq p Skip)=false ->excludes_site Ywn Y5C p=true ->Ywn target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Off Check Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[rewrite Yf0W,Off in Mark;discriminate|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 target_startup_checks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma target_spine_install {F} xs(e u:state 64 F)p:forallb(fun a=>negb(Ywn(Seq a Skip)) &&excludes_site Ywn Y5C a&&arena_check YA8 a)xs=true ->mapped e ->YZ e ->Ywn p=true ->reached(YS1 xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals(YVV e(List.app xs[YT6])))YeE=Some(ValWord key) /\ FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(target_action_before YT6 YGq e u p(proj1 M)eq_refl eq_refl Mark Path)as(t&Run&R).
destruct(Yf0V e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YVV;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct target_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[H0 Good];apply andb_true_iff in H0 as[Off No];apply Bool.negb_true_iff in Off.
destruct(target_action_before a(YS1 rest)e u p(proj1 M)Off No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(YwS YA8 YK5 _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YVV;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem Yf0X {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->Ywn p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y7U start))YeE=Some(ValWord key) /\ FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgO(YS1 YeJL))en p u)in Tail.
destruct(target_action_before YgO _ en u p(proj1 M)eq_refl eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(target_spine_install YeJL mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yzy en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y7U,YVV;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
Theorem Yf0Y {F}(start s t:state 64 F)key ret:List.In key YvF ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCD s ->evaluate(YCD,s)=(Some(panSem.Return ret),t) ->forall kb,FLOOKUP(globals(Y7U start))YeE=Some(ValWord kb) ->exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\w2n kb+128<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcS5 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcS2 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCP(YcS3 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:Ywn(Seq(Ymm key 24)(YcS4 key))=true)by(unfold Ywn;apply existsb_exists;exists key;auto).
intros kb InitKey.
destruct(Yf0X start u _ M B Chosen Reach)as(kb0&_&_&K0&_&base&H0&Below&_).
rewrite InitKey in K0;injection K0 as<-.
unfold Yn in H;rewrite H in H0;injection H0 as<-.
destruct(YaG(Ymm key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytu u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:YaJ(w2n hp+24)(globals v)).
{ exists(Yac hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(Yao _ _ Stable(_,v) (proj1 Mv)K _ _ Tail);exact Ptr|exact Below].
Qed.
Import QaRm QtT Qag.
Theorem Yf0Z {F}(start s:state 64 F)key cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)s ->List.In key YvF ->FLOOKUP(globals s)key=Some(ValWord cell) ->forall kb,FLOOKUP(globals(Y7U start))YeE=Some(ValWord kb) ->w2n kb+128<=w2n cell.
Proof.
intros M Base Site K Bind kb Init.
destruct(YccF start s(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(Yf0Y start u v key ret K M Base At Run kb Init)as(ptr&Ptr&L).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)), (f_equal(@globals 64 F)Frame:globals last=globals v),Ptr in Bind.
injection Bind as<-;exact L.
Qed.
End Qb8n.
Module Qb8o.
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
Import alignment.
Import list.
Import extra.
Import Parameters.
Import Qbq Qqp QzR QT Qag QZl Qav Qdc Qaxd Qbs QQ Qaq QJ QaS Qaxc QkH QN QG Qmo Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YTX(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "decode_host_input") |_=>false end.
Example input_key_marks:forallb(YaD YTX Y5C)(functions guestAst)=true/\ forallb(YaD YTX writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf0a {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YT6,s)=(None,t) ->reached YGq t p u ->YTX p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeJJ s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Yom YGq t(w2n key+128)Ct _ YTX(proj2 input_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaR _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma Yf0b {F} p q(e u:state 64 F)target:code e=Yi ->excludes_site YTX Y5C p=true ->YTX target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 input_key_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma Yf0c {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YTX Y5C a&&arena_check YA8 a)xs=true ->mapped e ->YZ e ->YTX p=true ->reached(YS1 xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals(YVV e(List.app xs[YT6])))YeE=Some(ValWord key) /\ FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(Yf0b YT6 YGq e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(Yf0a e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YVV;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(Yf0b a(YS1 rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(YwS YA8 YK5 _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YVV;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem Yf0d {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YTX p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y7U start))YeE=Some(ValWord key) /\ FLOOKUP(globals u)YeE=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgO(YS1 YeJL))en p u)in Tail.
destruct(Yf0b YgO _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(Yf0c YeJL mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yzy en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y7U,YVV;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qb8o.
Module QzF.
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
Import QhL QaB QaHQ Qb8o Qyp QaXY Qb8 Qdd Qb9 QbY QZ QT Qag QU QaNS QaVL QaVS Qbw Qaw QZl Qan Qaa Qah Qafd QaI Qa6 Qb2D QaVR QaUv Qb27 QaXJ Qaxd Qbd Qbs QaHn QaHq QaV0 Qd4 QaV5 QcB QaX QbN QjN QaUx QaUw QQ Qac Qai Qep Qb6T QaZ Qaf QaZI QaHs QJ QaS QaZ1 QkH QN QaWJ QaVT QaZ2 QaWK QaW0 QaW1 QaWL Qgn QG Qae QaI9 Qiz QaA Q71 Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition YOT {F}(start:state 64 F)(si:word 64):=forall kb,FLOOKUP(globals(Y7U start))YeE=Some(ValWord kb) ->w2n kb+128<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yf4 d ->evaluate(Yf4,d)=(None,c) ->reached Ynw c p u ->Yeg p=true ->exists si pl fin key b,YOT start si/\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YcwV(memory b)pl/\YciV b pl fin/\YZ b/\Yb5 b YcZ YcY YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycio input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(YchF input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yciv c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YchI h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YchG _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc4F input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(YchY start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc41 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAF si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(YcjB _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split.
{ intros kb Kb;destruct(Yf0d start d Yf4 M Base eq_refl At)as(k0&_&_&K&_&lim&Hlim&Fits).
rewrite Kb in K;injection K as<-;rewrite Hp in Hlim;injection Hlim as<-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcwX input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YcwY(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(YciW c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaH in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFo start d Yf4 M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Yf4,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yaf _ _(proj1 mpt_scratch_checks)Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+destruct(Ychl input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ychl input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
Qed.
Local Lemma initialized_setup_key_workspace input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists si pl(fin bs:word 64),YOT start si/\Ya u(strlit "si")si/\Ya u(strlit "pl")pl/\memory u si=Word pl/\ w2n YG<=w2n si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n fin/\YaJ(w2n fin)(globals u) /\YcwV(memory u)pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yeg Yev=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yciu HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YclF b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YclH v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Yclt h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Yclu db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycwb z u _ Mz Fz Rz)as(bs&Bstate&Bfloor).
destruct(Yclv z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Yclw last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(YcwY(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yq by lia;lia.
Qed.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->reached QG.entry_call start goal t ->Ya t(strlit "si")si ->exists b,reached QG.entry_call start base b/\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(YeX _ _ _ _ _ _ U C Hit)as(b&R&Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite<- (YnB _ _ _ _ _ _ _ U Frame(YN _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem Yf0e input ctxt s0 k s si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yn2 s ->Ya s(strlit "si")si ->YOT start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v&V&Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a&A&Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h&H&Sh).
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&Reach&Route).
destruct(Ycoe input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&_&_&_&_&Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr&pl&last&bs&Digit&Ptr&Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as<-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YAn t ->Ya t(strlit "si")si ->YOT start si.
Proof.
intros D start Root S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeX _ _ _ _ _ _ U C Root)as(s&Site&Path).
assert(MsCode:code s=Yi)by exact(YN _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y6W)Ypi s YAn t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavG,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y6W(Ylo "execute_block")YavF YAn)by(exact(proj2(proj2 U))).
rewrite(YnB _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode)Rest0),(YavD _ _ _ _ _ Alloc);reflexivity. }
unfold Ya in S;rewrite SiT in S.
destruct(YeX _ _ _ _ _ _(proj1 count_validation_path)C Site)as(v&At&q&endp& [= <-] &Edge&_& <-).
assert(Normal:evaluate(YKf,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(YbP _ _ _ _ _ Normal Logic.I)as(_&_&_&_&_&mid&_&_&_&_& ->).
exact(Yf0e input ctxt s0 k v si D At S).
Qed.
Theorem Yf0f input ctxt s0 k lower out pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->lower<=clock out ->Ya out(strlit "pl")pl ->w2n YG<=w2n pl/\YOT start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeX _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached Yjs en Yaq v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(YeiK input ctxt s0 k en lower D U P ltac:(pose proof(Yas _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&Sponge&Gap&Obj&_).
destruct(ProofBatch0076.Qb2D.timed_execute_caller start en M Entry)as(c&Call&Time&G&Mem&Slots&Same).
destruct(YeX _ _ _ _ start c(proj1 execute_from_setup)(proj1 M)Call)as(z&Z&q&endp& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:Ya c(strlit "si")si)by(unfold Ya in Si|-*;rewrite<-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(YgT _ _ _ V)as(w& ->);destruct(YMg en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
split;[lia|].
intros ws H;specialize(Digit ws H);lia.
Qed.
Local Opaque evaluate Yi guestAst.
Theorem Y4W input ctxt s0 k b lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->w2n YG<=w2n pl/\YOT start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(Yf0f input ctxt s0 k lower out pl D U P Visit).
- pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Path));lia.
- unfold Ya in*;rewrite<-Keep;exact Pl.
Qed.
End QzF.
Module Qb8p.
Import QT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf Qae QJ Qab QN QG QQ Qah Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import QtT QaRm QuS Qc4 QZl Qaxd Qaxc QaiZ QeI Qmf QBq QazA QazB Qb8n QzF Qgn Qaw.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yf0g {F}(head:state 64 F)(a:word 64):= (forall ws,FLOOKUP(globals head)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n a) /\ (forall kb,FLOOKUP(globals head)YeE=Some(ValWord kb) ->w2n kb+128<=w2n a).
Local Definition Yf0h(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "state_fresh_tx") |_=>false end.
Local Example fresh_observed:Ydsy Yf0h=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf0i input ctxt s0 k sys p head a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->reached body sys p head -> (Yf0g head a<->Yis start a/\YOT start a).
Proof.
intros D start Sys Path.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa guestAst _ s0 D)as Base.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&_&_&Init&Ksys&_).
destruct(Ydt0 start sys Yf0h Qc4.fresh_tx_call M Base(YHD _ _ D)fresh_observed eq_refl Fresh)as(ws&Hp&Wsys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
pose proof(YN _ _(proj1 M)_ _ Sys)as C.
assert(Key:FLOOKUP(globals head)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _ C Keep Path));exact Ksys. }
assert(Work:FLOOKUP(globals head)Yiu=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _ C(eq_refl:keeps_key Yiu YNl body=true)Path));exact Wsys. }
split;intros(W&K);split;intros x X.
- unfold Yn in Hp,X;rewrite Hp in X;injection X as<-;exact(W _ Work).
- rewrite Init in X;injection X as<-;exact(K _ Key).
- rewrite Work in X;injection X as<-;exact(W _ Hp).
- rewrite Key in X;injection X as<-;exact(K _ Init).
Qed.
Theorem Yf0j input ctxt s0 k sys p head key cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->reached body sys p head ->List.In key YvF ->FLOOKUP(globals sys)key=Some(ValWord cell) ->Yf0g head cell.
Proof.
intros D start Site Path K Bind.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa guestAst _ s0 D)as Base.
apply(proj2(Yf0i input ctxt s0 k sys p head cell D Site Path)).
split;[|exact(Yf0Z start sys key cell M Base Site K Bind)].
destruct(YccF start sys(proj1 M)Site)as(u&v&ret&last&At&Run&Frame&From&Cl).
destruct(YdZV start u v key ret K M Base(YHD _ _ D)At Run)as(ptr&Ptr&L).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Cl((proj1(forallb_forall _ _))Keys key K)From)), (f_equal(@globals 64 _)Frame:globals last=globals v),Ptr in Bind.
injection Bind as<-;exact L.
Qed.
End Qb8p.
Module Qb8q.
Import Qb8p Qau QaR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas Qab QaH QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaD Qae.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qawj QfA Qb3 QbO Qc1 Qan Q1J.
  Definition Yf0k {F}(head:state 64 F) (bs pl bo a:word 64):Prop:=Yf6 pl bo a \/ (w2n a+16<=w2n pl/\w2n a+8<=w2n bs/\w2n YG<=w2n a/\ Yf0g head a/\ forall nib,FLOOKUP(globals head)YaF=Some(ValWord nib) ->w2n nib+64<=w2n a).
Lemma Yf0l {F}(head:state 64 F)bs pl rows n log bo arr region tx a:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->Yf0k head bs pl bo a ->exists b len,YbE bs pl rows n log bo arr region tx b len/\YD b len a.
Proof.
intros P B[E|(_&End&Low&_)].
- exact(YvX bs pl rows n log bo arr region tx a P B E).
- exists(n2w 88:word 64),(w2n bs+80-88);split.
+right;right;right;right;right;split;reflexivity.
+unfold YD;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
Lemma Yf0m {F}(head s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:Y7 s bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->Yn s hp ->forall a,Yf0k head bs pl bo a ->w2n a+8<=w2n hp.
Proof.
intros Group H a[E|[L _]].
- exact(Yf0T s bs pl rows n bo arr tx log buf msg fence first packet stop hp Group H a E).
- destruct Group as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as<-.
pose proof(proj2(proj2(Limit pl 64 ltac:(left;left;left;right;left;auto))))as P;lia.
Qed.
End Qb8q.
Module Qb8r.
Import QaR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas Qab QaH QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaD Qae.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qawj QfA Qb3 Qb8m Q1J Qb8q.
Definition driver_orders {F} bs pl bo msg tx(head s:state 64 F):Prop:=Ysm msg tx s/\ forall a,Yf0k head bs pl bo a ->memory s a=memory head a.
Lemma Yf0n {F} bs pl bo msg tx(head x y:state 64 F):memory y=memory x ->driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros E(Q&K);split;[exact(Y8f msg tx x y E Q)|].
intros a H;rewrite E;exact(K a H).
Qed.
Lemma Yf0o {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:let owns:=Yai(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in Yn x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Y7 x bs tx msg fence first owns ->driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros owns Hp Keep G(Q&K);split;[exact(Yf0Q x y bs tx msg fence first owns hp Hp Keep G Q)|].
intros a H;exact(eq_trans(Keep a(Yf0m head x bs pl rows n bo arr tx log buf msg fence first packet stop hp G Hp a H))(K a H)).
Qed.
End Qb8r.
Module Qb8s.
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
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI Qag QbY Qab Qbi Qat QfS Qa0 Qa9 Qau.
Import alignment.
Import QbE Qdq QaD.
Import QsX Qpl QJw Qm5 QaJ Qbh QgR Qcf Qhl ProtectedGlobal Qag.
Definition delete_family:=Ydz(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QqV QaR Qsd.
Theorem Yf0p {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret(owns:word 64->N->Prop): (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->Y7 s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) -> (ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaU s(owner_record o bs tx msg)row r ->Ybl s hp r ->Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r)) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Cover(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yo r))by(congruence).
pose proof(Ywu s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(YaXm s t ret(proj1 M)Run Miss)as Eq.
destruct Ready as(Base&Width&Wide&Rep);apply(Ymt s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(Yd3i s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept&W).
split;[|split;[exact W|intros a High;apply Writes;intros(b&len&Seg&Lo&Hi);destruct Ready as(Base&Width&Wide&Rep);destruct(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&End);lia]];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxR:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Ypp s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t(strlit "bs")ret ltac:(cbn;auto)(proj1 M)Run);exact Bs|split;[rewrite(delete_global_read s t(strlit "ts")ret ltac:(cbn;auto)(proj1 M)Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*exact(conj Kept(conj Unique Bounds)).
Qed.
Theorem Yf0q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret(owns:word 64->N->Prop): (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->Y7 s bs tx msg fence first owns ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) -> (ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaU s(owner_record o bs tx msg)row r ->Ybl s hp r ->YEv s r) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Cover Group Member Slot M T Run Links.
apply(Yf0p s t bs pl rows n bo arr tx log builder msg fence first o row tab ret owns Cover Group Member Slot M T Run).
intros Ok hp r Ptr Binding Ready.
pose proof Binding as((_&Field) &_);rewrite Slot in Field;injection Field as Addr.
assert(Arg:Ya s(strlit "t")(Yo r))by(congruence).
exact(proj1(Yd4j s t hp r ret Ready(Links Ok hp r Ptr Binding Ready)(proj1 M)Arg Run)).
Qed.
End Qb8s.
Module Qb8t.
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
Import Qas Qat Qbi Qa0 QdO Qau QfS QaJ QaT Qm5 QJw QWh Qa9 QU QN QT QJ QZ QaQ.
Local Opaque evaluate Yi.
Theorem Yf0r {F}(s t:state 64 F)hp tx old fresh owns r spec ret:Ydn s hp owns(old++fresh) ->List.NoDup(map Yo(old++fresh)) ->List.Forall2(YaU s tx)tx_rows fresh ->List.In r fresh ->List.In spec tx_rows ->YaU s tx spec r ->~List.In(record_offset spec)[8;24;40;56] -> (forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo q)) ->YaB s hp q) ->owns tx 72 ->w2n tx+72<=dimword 64 ->code s=Yi ->Ya s(strlit "t")(Yo r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i[8;24;40;56] /\Yl t tx i=Word(Yo q)) ->YaB t hp q.
Proof.
intros Group ND Bind In Spec Binding Mutable Strong Own Fit C Arg Run q Q Case.
assert(R:List.In r(old++fresh))by(apply in_or_app;now right).
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Ywu s t r hp ret Ready C Arg Run)as Writes.
assert(Keep:forall i,List.In i[8;24;40;56] ->Yl t tx i=Yl s tx i).
{ intros i I;unfold Yl;apply Writes;apply(Yd3h r tx 72).
- intros b len d size[-> ->]Reg;exact(Apart tx 72 d size Own Reg).
- destruct I as[<-|[<-|[<-|[<-|[]]]]];unfold YD;rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
assert(Pre:List.In q old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo q)).
{ destruct Case as[I|(i&I&Slot)];[now left|right;exists i;rewrite<-Keep by exact I;auto]. }
rewrite map_app in ND.
assert(Ne:Yo r<>Yo q).
{ intros Eq;destruct Pre as[I|(i&I&Slot)].
- apply(NoDup_app_disj(map Yo old)(map Yo fresh)ND(Yo q));[now apply in_map|rewrite<-Eq;now apply in_map].
- pose proof(NoDup_app_remove_l _ _ ND)as Fnd.
rewrite<-(Ye7i s tx tx_rows fresh Bind)in Fnd.
pose proof Binding as((_&At) &_).
assert(L:List.In i(map record_offset tx_rows))by(destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;tauto).
assert(E:record_offset spec=i).
{ apply(Ye7j(Ye7h s tx)(map record_offset tx_rows)_ _ Fnd(in_map _ _ _ Spec)L).
unfold Ye7h;now rewrite At,Slot. }
apply Mutable;now rewrite E. }
destruct(Strong q Q Pre)as(Base&Width&Wide&Live).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Ygu s t hp hp _ _ _(table_lanes q)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Reg Cell;apply Writes;apply(Yd3h r b n a);[|exact Cell].
intros d sz p m[-> ->]Seg;exact(proj2 Group r q R Q Ne b n p m Reg Seg).
Qed.
End Qb8t.
Module Qb8u.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QU Qld QeB QqV Qm5 QaJ Qb5 Qmu QdO QoW Qnr Qa9 Qae Qau Qat QQ QN QT QJ ProtectedGlobal Qag.
Open Scope N_scope.
Local Opaque evaluate Yi.
Example delete_catalog_keys_checked:forallb delete_keeps[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf0s {F}(s t:state 64 F)hp dir segments records zones r index bs tx members ceiling ret:mapped s ->YcW s hp dir segments records zones ->Y9y s hp dir segments records zones ceiling ->YvK segments records zones r ->List.In r members ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->YaB s hp index ->Yau(YPu bs tx members)index ->Ybl s hp r ->Ya s(strlit "t")(Yo r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YcW t hp dir segments records zones/\YaB t hp index/\ FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo index)) /\ Y9y t hp dir segments records zones ceiling.
Proof.
intros M Dir Reads Sep Member Name Ready Protect Live Arg Run.
pose proof(Ywu s t r hp ret Live(proj1 M)Arg Run)as Writes.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof delete_catalog_keys_checked as K;rewrite forallb_forall in K;specialize(K k I).
apply Bool.andb_true_iff in K as(Closed&Body);exact(Yao _ _ Closed(_,s)(proj1 M)Body _ _ Run). }
pose proof Dir as(P&N&Floor&Bounds&Table&Cat).
assert(Ptr:Yn t hp).
{ unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact P. }
assert(Keep:forall p n,YeW s hp dir segments records zones p n ->forall a,YD p n a ->memory t a=memory s a).
{ intros p n Piece a[Lo Hi];apply Writes;intros(b&len&Seg&L&U).
destruct(Sep b len Seg)as(Cov&Ra&Za).
pose proof(YDN s hp dir segments records zones b len Cat Cov Ra Za p n Piece);unfold YU in*;lia. }
assert(Ix:YaB t hp index).
{ destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes index)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros p n a Piece[Lo Hi];apply Writes;intros(b&len&Seg&Lw&Up).
assert(B:YPu bs tx members b len)by(right;right;exists r;auto).
pose proof(Protect b len p n B Piece);unfold YU in*;lia. }
assert(K:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;right;now left).
split.
- exact(YqC s t hp hp dir segments segments records zones Dir M Dom Byte Ptr(N.le_refl _)(or_introl eq_refl)(Keys _(or_introl eq_refl))Keep).
- split;[exact Ix|split;[now rewrite K|]].
exact(YeDn s t hp hp dir segments segments records zones ceiling index Dir Reads Keep Name K Ready Ix).
Qed.
End Qb8u.
Module Qb8v.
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
Import QsX QdH.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ QaQ QaJ Qa9 Qat Qau QsX.
Import alignment.
Import Q8B Qaa1 QpE QsX QcU QoD Qm5 QJw QjB QKu Qjj.
  Lemma Yf0t:ordinary_or_raise truncate_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yf0u {F}(P:state 64 F->Prop): (forall x u,P x ->evaluate(truncate_body,dec_clock x)=(None,u) ->P u) ->forall s t,P s ->evaluate(YKU,s)=(None,t) ->P t.
Proof.
intros Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Ps E;change(evaluate(While YIV truncate_body,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s YIV)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[|injection E as<-;exact Ps];destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(truncate_body,dec_clock s))as[[o|]u]eqn:B.
- pose proof(Ys8 truncate_body Yf0t _ _ _ B)as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ B)as Used;cbn[dec_clock set_clock clock]in Used;exact(IH(clock u)ltac:(lia)u eq_refl t(Step s u Ps B)E).
Qed.
Theorem Yf0v {F}(s t:state 64 F)hp r ret:mapped s ->Ya s(strlit "t")(Yo r) ->YaT s hp r ->evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->YaT t hp r/\Ywz(YE8 r)(memory s)(memory t) /\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M T Row Run.
assert(Sh:exists sh e q,Yh guestFn_htab_truncate=Dec(strlit "stride")sh e(Seq YKU(panLang.Return q)))by(do 3 eexists;reflexivity).
destruct Sh as(sh&e&q&Sh);rewrite Sh in Run.
destruct(YdMH _ _ _ _ _ _ _ Run ltac:(discriminate))as(val&u&_&_&Body& ->).
set(s1:=set_var(strlit "stride")val s)in Body.
destruct(YNu _ _ _ _ _ Body)as[Loop|(m&Loop&Ret)].
{ exfalso;change(evaluate(While YIV truncate_body,s1)=(Some(panSem.Return ret),u))in Loop.
exact(Yb9g _ _(Ys8 truncate_body Yf0t)_ _ _ Loop). }
pose(P:=fun y:state 64 F=>mapped y/\Ya y(strlit "t")(Yo r) /\YaT y hp r/\ Ywz(YE8 r)(memory s)(memory y) /\memaddrs y=memaddrs s/\be y=be s).
assert(P1:P s1).
{ refine(conj M(conj _(conj(Yh6 s s1 hp r eq_refl eq_refl eq_refl Row)(conj(fun a _=>eq_refl)(conj eq_refl eq_refl))))).
unfold s1,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;cbn;exact T. }
assert(Step:forall y z,P y ->evaluate(truncate_body,dec_clock y)=(None,z) ->P z).
{ intros y z(My&Ty&Ry&Wy&Dy&By)B.
assert(Rd:YaT(dec_clock y)hp r)by(apply(YiZ y _ hp r);[unfold Yj,dec_clock;destruct y;reflexivity|exact Ry]).
destruct(Yd4s(dec_clock y)z hp r My Ty Rd B)as(Loc&Rz).
destruct(YaXq(dec_clock y)z(proj1 My)B)as(_&ret' & (args&ls&sh' &en&last&Lookup&At&Vars&Del&End&Tab) &_).
destruct(YiZ _ en hp r At Rd)as(Ready&_).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code(dec_clock y));exact(proj1 My)).
pose proof(Ywu en last r hp ret' Ready Code(Tab _ Ty)Del)as Wd.
destruct(evaluate_invariants _ _ _ _ B)as(Dz&_&Bz&_).
split;[exact(YI _ _ _ _ B My)|split;[unfold Ya;rewrite Loc;exact Ty|split;[exact Rz|split]]].
- intros a Na;rewrite(f_equal(@memory 64 F)End:memory z=memory last),(Wd a Na).
rewrite(f_equal(@memory 64 F)At:memory en=memory(dec_clock y));exact(Wy a Na).
- split;[rewrite Dz;exact Dy|rewrite Bz;exact By]. }
pose proof(Yf0u P Step s1 m P1 Loop)as(_&_&Rm&Wm&Dm&Bm).
destruct(YdhK _ _ _ _ Ret)as(Mu&_).
destruct(evaluate_invariants _ _ _ _ Ret)as(Du&_&Bu&_).
split;[|split;[|split]].
- apply(Yh6 m _ hp r);[exact Mu|exact Du|exact Bu|exact Rm].
- intros a Na;change(memory u a=memory s a);rewrite Mu;exact(Wm a Na).
- change(memaddrs u=memaddrs s);rewrite Du;exact Dm.
- change(be u=be s);rewrite Bu;exact Bm.
Qed.
  Theorem Yf0w {F}(s t:state 64 F)hp owns prefix r suffix ret:let members:=prefix++r::suffix in mapped s ->Ya s(strlit "t")(Yo r) ->YaT s hp r ->Ydn s hp owns members ->List.NoDup(map Yo members) ->evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->Ydn t hp owns members/\YaT t hp r/\memaddrs t=memaddrs s/\be t=be s/\ forall b n a,owns b n ->YD b n a ->memory t a=memory s a.
Proof.
intros members M T Row Group Unique Run.
destruct(Yf0v s t hp r ret M T Row Run)as(Rt&W&D&B).
pose proof Rt as((_&_&_&Rep) &_).
destruct(Yd3i s t hp owns prefix r suffix Group Unique D B W Rep)as(G&Keep).
exact(conj G(conj Rt(conj D(conj B Keep)))).
Qed.
End Qb8v.
Module Qb8w.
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
Import QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ QaQ QaJ Qa9 Qat Qau QZ.
Import alignment.
Import Q8B Qaa1 QpE Qb8v QcU Qfu Q9X Qjj QaA QEH QoD Qm5 QZ Que QU Qag QxH.
  Lemma Yf0x {F}(s u:state 64 F)child ti ni tab:code s=Yi ->Ya s(strlit "child")child ->Yl s child ti=panSem.Word tab ->evaluate(YQd ti ni,s)=(None,u) ->exists en z v,Ya en(strlit "t")tab/\Yj en=Yj s/\ evaluate(Yh guestFn_htab_truncate,en)=(Some(panSem.Return v),z) /\u=set_locals(locals s)z.
Proof.
intros C Child T E.
unfold YQd in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try discriminate E.
cbn[extra.OPT_MMAP]in A.
destruct(eval s(YlN ti))as[table_value|]eqn:Tv in A;try discriminate A.
destruct(eval s(YlN ni))as[saved_value|]eqn:Nv in A;try discriminate A;injection A as<-.
assert(Ev:table_value=ValWord tab).
{ change(eval s(panLang.Load One(QU.increment(strlit "child") (n2w ti)))=Some table_value)in Tv;cbn[eval]in Tv;rewrite(Ybj s _ _(n2w ti)Child)in Tv.
cbn[ValWord is_wf_shape mem_load mem_load_f]in Tv;destruct(classical_dec _)in Tv;try discriminate Tv.
unfold Yl in T;rewrite T in Tv;injection Tv as<-;reflexivity. }
subst table_value.
assert(Fn:FLOOKUP Yi(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(Yh guestFn_htab_truncate,One)))by(vm_compute;reflexivity).
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in E;try discriminate E.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(clock s=?0)eqn:Clock in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
lazymatch type of E with context[evaluate(?p,entry)]=>destruct(evaluate(p,entry))as[[r|]z]eqn:B in E end;try discriminate E.
destruct r;try discriminate E;destruct(negb _)in E;try discriminate E;injection E as<-.
exists entry,z,v;split;[reflexivity|split;[reflexivity|split;[exact B|reflexivity]]].
Qed.
Theorem Yf0y {F}(e t:state 64 F)child ret hp owns members rA rK:mapped e ->Ya e(strlit "child")child ->Ydn e hp owns members ->List.NoDup(map Yo members) ->List.In rA members ->List.In rK members ->Yo rA<>Yo rK ->YaT e hp rA ->YaT e hp rK ->Yl e child 168=panSem.Word(Yo rA) ->Yl e child 176=panSem.Word(Yo rK) -> ~YE8 rA(child+n2w 176)%w ->evaluate(Yh guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->Ydn t hp owns members/\YaT t hp rA/\YaT t hp rK/\ memaddrs t=memaddrs e/\be t=be e/\ (forall b n a,owns b n ->YD b n a ->memory t a=memory e a) /\ (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
Proof.
intros M Ch G U IA IK Ne RA RK SA SK Keep176 Run.
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))access_keys k In)as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qag.Yao k YeuT Closed(_,e)(proj1 M)Checked _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
pose proof(proj2 G rK rA IK IA(fun E=>Ne(eq_sym E)))as ApKA.
rewrite child_access_shape in Run.
destruct(YNu _ _ _ _ _ Run)as[R1|(u&R1&R2)].
{ destruct(YbP _ _ _ _ _ R1 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf0x e u child 168 264 _(proj1 M)Ch SA R1)as(en1&z1&v1&T1&Fr1&Run1& ->).
assert(M1:mapped en1)by(change(mapped(Yj en1));rewrite Fr1;exact M).
assert(RA1:YaT en1 hp rA)by exact(YiZ e en1 hp rA Fr1 RA).
assert(RK1:YaT en1 hp rK)by exact(YiZ e en1 hp rK Fr1 RK).
assert(G1:Ydn en1 hp owns members)by exact(YWk e en1 hp owns members Fr1 G).
destruct(Yf0v en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_&W1&_&_).
destruct(in_split _ _ IA)as(pa&sa&EA).
rewrite EA in G1,U.
destruct(Yf0w en1 z1 hp owns pa rA sa v1 M1 T1 RA1 G1 U Run1)as(Gz1&RAz&Dz1&Bz1&Kz1).
rewrite<-EA in Gz1,U.
pose proof(Yd5y en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in*.
assert(Cu:code u=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(Yj en1)=Yi);rewrite Fr1;exact(proj1 M)).
assert(SKu:Yl u child 176=panSem.Word(Yo rK)).
{ unfold Yl in*;change(memory z1(child+n2w 176)%w=panSem.Word(Yo rK)).
rewrite(W1 _ Keep176);change(memory(Yj en1)(child+n2w 176)%w=panSem.Word(Yo rK));rewrite Fr1;exact SK. }
destruct(YNu _ _ _ _ _ R2)as[R3|(w&R3&R4)].
{ destruct(YbP _ _ _ _ _ R3 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf0x u w child 176 272 _ Cu Ch SKu R3)as(en2&z2&v2&T2&Fr2&Run2& ->).
assert(M2:mapped en2)by(change(mapped(Yj en2));rewrite Fr2;exact(YI _ _ _ _ Run1 M1)).
assert(Fu:Yj u=Yj z1)by reflexivity.
assert(RK2:YaT en2 hp rK)by exact(YiZ u en2 hp rK Fr2(YiZ z1 u hp rK Fu RKz)).
assert(RA2:YaT en2 hp rA)by exact(YiZ u en2 hp rA Fr2(YiZ z1 u hp rA Fu RAz)).
assert(G2:Ydn en2 hp owns members)by exact(YWk u en2 hp owns members Fr2(YWk z1 u hp owns members Fu Gz1)).
destruct(Yf0v en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_&W2&_&_).
destruct(in_split _ _ IK)as(pk&sk&EK).
rewrite EK in G2,U.
destruct(Yf0w en2 z2 hp owns pk rK sk v2 M2 T2 RK2 G2 U Run2)as(Gz2&RKz2&Dz2&Bz2&Kz2).
rewrite<-EK in Gz2,U.
pose proof(Yd5y en2 z2 hp rK rA RA2 ApKA Dz2 Bz2 W2)as RAz2.
set(w:=set_locals(locals u)z2)in*.
assert(Ft:Yj t=Yj w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _<-;reflexivity. }
assert(Fw:Yj w=Yj z2)by reflexivity.
rewrite Fw in Ft.
split;[exact(YWk z2 t hp owns members Ft Gz2)|].
split;[exact(YiZ z2 t hp rA Ft RAz2)|].
split;[exact(YiZ z2 t hp rK Ft RKz2)|].
split;[exact Dom|split;[exact Byt|split;[|exact Keys]]].
intros b n a O C.
rewrite(f_equal(@memory 64 F)Ft:memory t=memory z2),(Kz2 b n a O C).
change(memory(Yj en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(Kz1 b n a O C).
change(memory(Yj en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.
    Theorem Yf0z {F}(e t:state 64 F)child ret hp owns members rA rK:mapped e ->Ya e(strlit "child")child ->Ydn e hp owns members ->List.In rA members ->List.In rK members ->Yo rA<>Yo rK ->YaT e hp rA ->YaT e hp rK ->Yl e child 168=panSem.Word(Yo rA) ->Yl e child 176=panSem.Word(Yo rK) -> ~YE8 rA(child+n2w 176)%w ->evaluate(Yh guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->Ywz(fun a=>YE8 rA a \/YE8 rK a)(memory e)(memory t).
Proof.
intros M Ch G IA IK Ne RA RK SA SK Keep176 Run.
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
rewrite child_access_shape in Run.
destruct(YNu _ _ _ _ _ Run)as[R1|(u&R1&R2)].
{ destruct(YbP _ _ _ _ _ R1 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf0x e u child 168 264 _(proj1 M)Ch SA R1)as(en1&z1&v1&T1&Fr1&Run1& ->).
assert(M1:mapped en1)by(change(mapped(Yj en1));rewrite Fr1;exact M).
assert(RA1:YaT en1 hp rA)by exact(YiZ e en1 hp rA Fr1 RA).
assert(RK1:YaT en1 hp rK)by exact(YiZ e en1 hp rK Fr1 RK).
destruct(Yf0v en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_&W1&Dz1&Bz1).
pose proof(Yd5y en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in*.
assert(Fu:Yj u=Yj z1)by reflexivity.
assert(Cu:code u=Yi)by(change(code z1=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(Yj en1)=Yi);rewrite Fr1;exact(proj1 M)).
assert(SKu:Yl u child 176=panSem.Word(Yo rK)).
{ unfold Yl in*;change(memory z1(child+n2w 176)%w=panSem.Word(Yo rK)).
rewrite(W1 _ Keep176);change(memory(Yj en1)(child+n2w 176)%w=panSem.Word(Yo rK));rewrite Fr1;exact SK. }
destruct(YNu _ _ _ _ _ R2)as[R3|(w&R3&R4)].
{ destruct(YbP _ _ _ _ _ R3 Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q. }
destruct(Yf0x u w child 176 272 _ Cu Ch SKu R3)as(en2&z2&v2&T2&Fr2&Run2& ->).
assert(M2:mapped en2)by(change(mapped(Yj en2));rewrite Fr2;exact(YI _ _ _ _ Run1 M1)).
assert(RK2:YaT en2 hp rK)by exact(YiZ u en2 hp rK Fr2(YiZ z1 u hp rK Fu RKz)).
destruct(Yf0v en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_&W2&_&_).
set(w:=set_locals(locals u)z2)in*.
assert(Ft:Yj t=Yj w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _<-;reflexivity. }
intros a Na.
rewrite(f_equal(@memory 64 F)Ft:memory t=memory z2),(W2 a(fun X=>Na(or_intror X))).
change(memory(Yj en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(W1 a(fun X=>Na(or_introl X))).
change(memory(Yj en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.
End Qb8w.
Module Qnc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QT QaR Qpl QpW Qbi Qa0 QnC Qaa QZ QaJ Qat Qa9 QaT Qae Qad Qkk.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YSc {F}(s:state 64 F)hp r c k:Ybl s hp r ->YV r c k ->w2n c+k<=w2n hp.
Proof.
intros(_&_&Wide& (_&_&_&_&End&pos&next&live&slots&Lay&_))Seg.
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YV,YIi,Yr5 in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Qat.table_stride in*;lia.
Qed.
Lemma Yf10 {F}(s t:state 64 F)hp owns rows:Ydn s hp owns rows ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydn t hp owns rows.
Proof.
intros[All Peers]Dom Be Keep;split;[|exact Peers].
intros r I;destruct(All r I)as(Ready&Apart);split;[|exact Apart].
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Be).
intros b n a Seg(Lo&Hi);apply Keep;pose proof(YSc s hp r b n Ready Seg);lia.
Qed.
Lemma Yf11 {F}(s t:state 64 F)(base:word 64)rows items(bound:N): (forall row,List.In row rows ->record_offset row+8<=bound) ->w2n base+bound<=dimword 64 ->memaddrs t=memaddrs s ->(forall a,w2n base<=w2n a ->w2n a+8<=w2n base+bound ->memory t a=memory s a) ->List.Forall2(YaU s base)rows items ->List.Forall2(YaU t base)rows items.
Proof.
intros Off Room Dom Keep R;induction R as[|row item rs its((D&V) &Sz&St)Rest IH];constructor.
- split;[split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact V| |]]|exact(conj Sz St)].
+rewrite Yq by(pose proof(Off row(or_introl eq_refl));lia);lia.
+rewrite Yq by(pose proof(Off row(or_introl eq_refl));lia);pose proof(Off row(or_introl eq_refl));lia.
- apply IH;intros r In;exact(Off r(or_intror In)).
Qed.
Theorem Yji {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(hp&old&fresh&warm&Hp&Al&Lim&O1&O2&O3&O4&O5&Bs&Ts&Rb&Rt&Rm&G&Nd&Own)Dom Be Keys Keep.
assert(SS:w2n Yy=scratchStart)by(rewrite YGa,YeUx;reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp)as Hd.
exists hp,old,fresh,warm;split;[unfold Yn;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(Yf10 s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(Yf11 s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf11 s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(Yf11 s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.
  End Qnc.
Module Qb8x.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH.
Import asm.
Import QmZ QaP Qf0 QpE QJ Qaa QaQ QaJ Qa9 Qat Qau.
Import alignment.
Import Q8B Qaa1 QpE Qm5 Qat Qau Qas QaQ Qaa Qa9 QaT QNQ Qnc Qap Qad.
Import Parameters.
  Lemma Yf12 {F}(s:state 64 F)hp(small big:word 64->N->Prop)rs: (forall b n,small b n ->big b n) ->Ydn s hp big rs ->Ydn s hp small rs.
Proof.
intros Sub(Each&Pair);split;[|exact Pair].
intros r In;destruct(Each r In)as(Rd&Ap);split;[exact Rd|].
intros b n c k Sm Seg;exact(Ap b n c k(Sub b n Sm)Seg).
Qed.
Lemma Yf13(m m':YxU)rA rK q:Ywz(fun a=>YE8 rA a \/YE8 rK a)m m' ->Yau(YV rA)q ->Yau(YV rK)q ->forall b len cell,YV q b len ->YD b len cell ->m' cell=m cell.
Proof.
intros W ApA ApK b len cell Sq Cq;apply W;intros[(c&k&Sa&Ca)|(c&k&Sk&Ck)].
- pose proof(ApA c k b len Sa Sq)as X;unfold YU,YD in*;lia.
- pose proof(ApK c k b len Sk Sq)as X;unfold YU,YD in*;lia.
Qed.
Lemma Yf14(l:list table_instance)x y:List.NoDup(map Yo l) ->List.In x l ->List.In y l ->Yo x=Yo y ->x=y.
Proof.
induction l as[|h tl IH];intros U Ix Iy E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct Ix as[<-|Ix],Iy as[<-|Iy];auto.
- exfalso;apply Nh;rewrite E;apply in_map;exact Iy.
- exfalso;apply Nh;rewrite<-E;apply in_map;exact Ix.
Qed.
Lemma Yf15(pre:list table_instance)a b:List.NoDup(map Yo(pre++[a;b])) ->Yo a<>Yo b.
Proof.
intros U E;rewrite map_app in U;apply NoDup_app_remove_l in U;cbn in U.
inversion U as[|? ? Na _];subst;apply Na;rewrite E;left;reflexivity.
Qed.
Lemma Yf16(l1 l2:list table_instance)x y:List.NoDup(map Yo(l1++l2)) ->List.In x l1 ->List.In y l2 ->Yo x<>Yo y.
Proof.
induction l1 as[|h tl IH];intros U I1 I2 E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct I1 as[<-|I1].
- apply Nh;rewrite E;rewrite map_app;apply in_or_app;right;apply in_map;exact I2.
- exact(IH Ut I1 I2 E).
Qed.
  Lemma Yf17 {F}(s:state 64 F)hp r child:YH child ->Ybl s hp r ->w2n hp<=w2n Yy ->~YE8 r(child+n2w 176)%w.
Proof.
intros(Lo&Hi&_)Rd Lim(c&k&Sg&C1&C2).
pose proof(YSc s hp r c k Rd Sg)as Below.
pose proof YeTk as LS.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Fit:w2n child+176<dimword 64)by(unfold scratchEnd in Hi;lia).
rewrite Yq in C1,C2 by exact Fit.
unfold scratchStart in*;lia.
Qed.
    End Qb8x.
Module Qb8y.
Import Qb8r Qb8q Qco Qb2 QcC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QZ.
Import asm.
Import QQ Qbv Qae Qaa QaJ Qa9 Qat Qau QZ.
Import alignment.
Import Qb8w QTb QbE Qdq Qko QeR QaR Qat Qau Qbi QaD Qas Qc2 QbO Qbm Qa0 Qbv Qaa Qa9 QZ QaT Qap.
Import Parameters.
Import Qb2 Qco.
  Import Qb8k Qyq Qb8x QH0 QnJ Qld QoW QeB Qb5 QcF Qa4.
  Theorem Yf18 {F}(s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:mapped s ->Ya s(strlit "child")child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->YbF s msg ->YjZ s msg 152 ->YjZ s msg 160 ->Ybi s child msg ->YH child ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t/\ YbF t msg/\YjZ t msg 152/\YjZ t msg 160/\ (forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M Ch Cover(RT&WC&Prot&h&st&H&Nx&Rst&Upper)HO L152 L160(A168&A176)Fr Run.
assert(C168:Yl s child 168=Yl s msg 152)by(rewrite !Ybx,A168;reflexivity).
assert(C176:Yl s child 176=Yl s msg 160)by(rewrite !Ybx,A176;reflexivity).
pose proof RT as(hp&old&fresh&warm&Hp&Al&Lim&BsTx&TxF&FM&MF&FH&Bs&Ts&Bo&Bf&Bw&G&U&OB).
unfold message_access_rows in Bw.
inversion Bw as[|xA wA lA wl RepA Bw2];subst.
inversion Bw2 as[|xK wK lK wl2 RepK Bw3];subst.
inversion Bw3;subst.
set(members:=(old++fresh)++[wA;wK])in*.
assert(Layout:Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(Yf12 s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:Yo wA<>Yo wK)by exact(Yf15 _ _ _ U).
pose proof RepA as((_&SA0) &_&_);pose proof RepK as((_&SK0) &_&_);cbn[record_offset]in SA0,SK0.
destruct(L152 hp Hp)as(r1&S1&T1).
assert(E1:r1=wA).
{ apply(Yf14 members);[exact U| |exact IA|].
- exact(YecQ s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2&S2&T2).
assert(E2:r2=wK).
{ apply(Yf14 members);[exact U| |exact IK|].
- exact(YecQ s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:Yl s child 168=Word(Yo wA))by(rewrite C168;exact S1).
assert(SK:Yl s child 176=Word(Yo wK))by(rewrite C176;exact S2).
pose proof(Yf17 s hp wA child Fr(proj1 T1)Lim)as K176.
destruct(Yf0y s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt&TAt&TKt&Dt&Bt&Keep&Keys).
pose proof(Yf0z s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
assert(Hpt:Yn t hp)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact Hp).
assert(Bst:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Keys by(cbn;tauto);exact Bs).
assert(Tst:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
assert(Ht0:forall hp0,Yn t hp0 ->hp0=hp)by(intros hp0 H0;unfold Yn in*;rewrite Hpt in H0;inversion H0;reflexivity).
assert(Fit80:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Fit72:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
assert(Fit176:w2n msg+176<=dimword 64)by(pose proof(w2n_lt first);lia).
assert(OwnBs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(OwnTx:owns tx 72)by(apply Cover;left;right;auto).
assert(OwnMsg:owns fence(w2n first-w2n fence))by(apply Cover;right;split;reflexivity).
assert(MsgMem:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Le;apply(Keep fence(w2n first-w2n fence));[exact OwnMsg|unfold YD;rewrite Yq by lia;lia]. }
assert(Slot:forall base off len v,owns base len ->w2n base+len<=dimword 64 ->off+8<=len ->Yl s base off=v ->Yl t base off=v).
{ intros base off len v O Fit Le S;unfold Yl in*;rewrite(Keep base len _ O);[exact S|unfold YD;rewrite Yq by lia;lia]. }
assert(Fbs:Ypp s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:Ypp s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:Ypp s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold YD in*;lia]. }
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Bwt:List.Forall2(YaU t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(RTt:Y7 t bs tx msg fence first owns).
{ exists hp,old,fresh,[wA;wK].
exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
assert(Other:forall q,List.In q members ->Yo q<>Yo wA ->Yo q<>Yo wK ->forall b len cell,YV q b len ->YD b len cell ->memory t cell=memory s cell).
{ intros q I NA NK;exact(Yf13 _ _ wA wK q W(proj2 G q wA I IA NA)(proj2 G q wK I IK NK)). }
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ pose proof HO as(A&K);unfold load_table in A,K;unfold Yl in S1,S2;rewrite S1 in A,K;rewrite S2 in K.
change(w2n msg+176<=w2n(Yo wA))in A.
change(w2n(Yo wA)+88<=w2n(Yo wK))in K.
intros a End;apply W;intros[(b&len&Seg&C)|(b&len&Seg&C)];unfold YD in C.
- pose proof(Ymk s hp wA b len(proj1 T1)Seg);lia.
- pose proof(Ymk s hp wK b len(proj1 T2)Seg);lia. }
assert(Names:forall k,List.In k[strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_rollback_child_access)ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
assert(Preserve:forall ix,YaB s hp ix -> (forall b len,YV ix b len ->w2n b+len<=w2n fence) ->YaB t hp ix).
{ intros ix(Base&Wd&Wide&Live)Ceiling.
split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes ix)_ Live(N.le_refl _)Wd eq_refl Dt Bt).
intros b len a Seg C;specialize(Ceiling b len Seg);unfold YD in C;apply Early;lia. }
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof(Preserve st Rst Upper)as RstV.
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st)))by(rewrite Names by(cbn;tauto);exact Nx).
assert(Storage:Yjp t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybl t hp r)by(intros r I;exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))).
assert(Eo:old'=old).
{ refine(eq_sym(YtW t hp hp' bs _ old old' Bot B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(YtW t hp hp' tx _ fresh fresh' Bft T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp Bo Bf(fun r I=>proj1(proj1 G r(in_or_app _ _ _(or_introl I))))Nx Rst). }
assert(MsgW:forall off v,off+8<=176 ->Yl s msg off=v ->Yl t msg off=v).
{ intros off v Le S;unfold Yl in*;rewrite(MsgMem off Le);exact S. }
split.
2:{ split;[unfold YbF,load_table in*;rewrite(MsgMem 152 ltac:(lia)),(MsgMem 160 ltac:(lia));exact HO|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wA;split;[exact(MsgW 152 _ ltac:(lia)S1)|exact TAt]|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wK;split;[exact(MsgW 160 _ ltac:(lia)S2)|exact TKt]|exact(conj Early Keep)]. }
split;[exact RTt|split;[|split;[exact Storage|exists hp,st;exact(conj Hpt(conj Nt(conj RstV Upper)))]]].
destruct WC as(hc&segments&records&zones&oldc&freshc&index&Hc&Dir&Boc&Bfc&Grc&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
assert(Eh:hc=hp)by(unfold Yn in*;rewrite Hp in Hc;inversion Hc;reflexivity).
subst hc.
assert(Eo:oldc=old).
{ apply(Yxk s hp hp bs _ oldc old Boc Bo);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_introl I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Ef:freshc=fresh).
{ apply(Yxk s hp hp tx _ freshc fresh Bfc Bf);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
subst oldc freshc.
assert(Parts:forall b len,YeW s hp dir segments records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Piece a[L High];pose proof(proj1 Reads b len Piece);apply Early;lia. }
pose proof(YqC s t hp hp dir segments segments records zones Dir M Dt Bt Hpt(N.le_refl _)(or_introl eq_refl)(Names _(or_introl eq_refl))Parts)as Dirt.
pose proof(Preserve index Ready(proj2 Reads index Name Ready))as Readyt.
pose proof(Names _(or_intror(or_introl eq_refl)))as Idx.
pose proof(eq_trans Idx Name)as Namet.
pose proof(YeDn s t hp hp dir segments segments records zones(w2n fence)index Dir Reads Parts Name Idx Ready Readyt)as Readst.
assert(Grt:Ydn t hp(YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh)).
{ split;[|exact(proj2 Grc)].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))|exact(proj2(proj1 Grc r I))]. }
assert(Strongt:forall r,List.In r(old++fresh) -> (List.In r old \/exists i,List.In i[8;24;40;56] /\Yl t tx i=Word(Yo r)) ->YaB t hp r).
{ intros r I C.
assert(Cs:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct C as[O|(i&Ii&Gi)];[left;exact O|right;exists i;split;[exact Ii|]].
assert(Li:i+8<=72)by(cbn in Ii;repeat destruct Ii as[<-|Ii];try contradiction;lia).
unfold Yl in*;rewrite<-(Keep tx 72(tx+n2w i)%w OwnTx);[exact Gi|unfold YD;rewrite Yq by lia;lia]. }
pose proof(Strong r I Cs)as(Base&Width0&Wide&Contents).
assert(Ir:List.In r members)by(apply in_or_app;left;exact I).
assert(NA:Yo r<>Yo wA)by exact(Yf16 _ _ r wA U I(or_introl eq_refl)).
assert(NK:Yo r<>Yo wK)by exact(Yf16 _ _ r wK U I(or_intror(or_introl eq_refl))).
split;[exact Base|split;[exact Width0|split;[exact Wide|]]].
refine(Ygu s t hp hp _ _ _(table_lanes r)_ Contents(N.le_refl _)Width0 eq_refl Dt Bt _).
exact(Other r Ir NA NK). }
exists hp,segments,records,zones,old,fresh,index.
exact(conj Hpt(conj Dirt(conj Bot(conj Bft(conj Grt(conj Strongt(conj Sep(conj Namet(conj Width(conj Start(conj Readyt(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions Readst))))))))))))))))).
Qed.
Import QdB Qwm.
Corollary Yf19 {F}(head s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:mapped s ->Ya s(strlit "child")child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->driver_orders bs pl bo msg tx head s ->YjZ s msg 152 ->YjZ s msg 160 ->Ybi s child msg ->YH child ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t/\ driver_orders bs pl bo msg tx head t/\YjZ t msg 152/\YjZ t msg 160.
Proof.
intros M Ch Cover Inv((Warm&Fields) &Old)AA AK Links Fr Run.
destruct(Yf18 s t child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Ch Cover Inv Warm AA AK Links Fr Run)as(Post&WarmT&At&Kt&Early&Keep).
split;[exact Post|split;[|exact(conj At Kt)]].
pose proof(proj1 Inv)as(h&_&_&_&_&_&_&_&Tx&FM&_&_&_&_&_&_&_&_&_&Limit).
pose proof(w2n_lt h);pose proof(w2n_lt fence).
split.
- split;[exact WarmT|apply(Yic s t tx Fields)].
intros spec I;pose proof(YDh spec I);unfold Yl;apply Early;rewrite Yq by lia;lia.
- intros a E.
assert(C:forall b len,YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Limit pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Limit bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as B.
destruct(Yf0l head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)E)as(b&len&R&Within).
exact(eq_trans(Keep b len a(C b len R)Within)(Old a E)).
Qed.
End Qb8y.
Module Qb8z.
Import Qb8r Qco Qb2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb8k Qb8y Qap QjU Qb2 QEo Qco QJn QvD QQ Qko QaD Qas Qae QZ Qab.
Import QcU.
Lemma Yf1A {F}(s t:state 64 F)msg off:Yj t=Yj s ->YjZ s msg off ->YjZ t msg off.
Proof.
intros E Link hp H;change(Yn(Yj t)hp)in H;rewrite E in H.
destruct(Link hp H)as(r&Slot&Row);exists r;split;[|exact(YiZ s t hp r E Row)].
unfold Yl;rewrite(f_equal(@memory 64 F)E:memory t=memory s);exact Slot.
Qed.
Theorem Yf1B {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage:mapped s ->Ya s(strlit "child")child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->driver_orders bs pl bo msg tx head s ->YfF s bound child account storage ->Ybi s child msg ->YH child ->evaluate(YiJ,s)=(None,t) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t/\ driver_orders bs pl bo msg tx head t/\YjZ t msg 152/\YjZ t msg 160.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call.
pose proof(proj1 Inv)as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Gr&_).
destruct(YWl s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_&A&K).
pose proof Access as(AT&KT&_);pose proof Links as(LA&LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YYa s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:YjZ s msg 152).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists account;split;[rewrite AT,LA;apply Ybx|exact A]. }
assert(AK:YjZ s msg 160).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists storage;split;[rewrite KT,LK;apply Ybx|exact K]. }
destruct(Yf19 head en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover(Yf0N s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv) (Yf0n bs pl bo msg tx head s en eq_refl Orders) (Yf1A s en msg 152 eq_refl AA)(Yf1A s en msg 160 eq_refl AK)Links Fr Body)as(Post&Q&AA' &AK').
set(u:=set_locals(locals s)last).
split;[exact(Yf0N last u bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Post)|].
split;[exact(Yf0n bs pl bo msg tx head last u eq_refl Q)|exact(conj(Yf1A last u msg 152 eq_refl AA')(Yf1A last u msg 160 eq_refl AK'))].
Qed.
End Qb8z.
Module QA1.
Import Qb8r.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb8k Qap QQ QaD Qas Qae Qab.
Import Qb8l QtD Qb5 Qaa QDD QaG Qb3.
Import Parameters.
Open Scope N_scope.
Section Accounting.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Definition YbG(s:state 64 F):=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s/\ driver_orders bs pl bo msg tx head s.
Lemma YwU(s t:state 64 F):mapped s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->YbG s ->YbG t.
Proof.
intros M D B Keys St Words((Tables&Catalog&Storage) &Orders).
pose proof Tables as(hp&os&fs&ws&H&A&Max&_).
change(w2n hp<=scratchStart)in Max.
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Words;lia).
destruct(Yf0O s t hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns M D B Keys H Low(fun _ _ W=>or_introl W)Tables Catalog)as(T' &C').
split;[|exact(Yf0o head s t bs pl rows n bo arr tx log buf msg fence first packet stop hp H Low Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(Yf0M s t bs tx buf arr msg fence first owns Tables Storage D B).
- intros h P;unfold Yn;rewrite Keys by(cbn;tauto);exact P.
- exact St.
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as E;injection E as<-;exact(Low a L).
Qed.
Lemma Yf1C(s t:state 64 F)parent r:mapped s ->YF s parent ->YH parent ->evaluate(Yo9,s)=(r,t) ->YbG s ->YbG t.
Proof.
intros M Act(Low&High&_)Run Inv.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YwU s t M D B(fun k _=>Y7A s t r k(proj1 M)Run) (Y7A s t r _(proj1 M)Run));[|exact Inv].
intros a Bound;apply(YNQ s t parent r(proj1 M)Act Run a).
intros i I E;subst a;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in High;change(dimword 64)with 18446744073709551616 in*.
rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Accounting.
End QA1.
Module Qb90.
Import Qb8q.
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
Import Qaa QN QT QU QQ Qae Qbm QaT QZ Qbi Qat Qa0 Qa9 Qau Qc2 QbO QbE QaD Qb3 QsX Qpl QJw Qm5 QaJ QgR Qhl Qas QTb Qb8s Qb8t Qb8u Qsd Qb5 QcC Qyq QnJ QcF Qa4 QcU QA1 QdB.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yf1D {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab -> (exists h row,Yn s h/\Yo row=tab/\YaT s h row) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M((Tables&Cat&Prot&hs&st&Hs&Nx&Rst&Upper) & (Warm0&Fields) &Old)Spec Mut Slot(hq&row&Hq&Erow&Trunc)Arg Run.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaU s tx spec r ->Ybl s hp r ->YEv s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Yba s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yf0q s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Yxk s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Yxk s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybv s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yo r))by(congruence).
destruct(Yf0s s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence)ret M Dir Reads(Sep r I)I Name Ready Apart Live ArgR Run)as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:Y0I t hp(Yo r)(Yaw r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd4j s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXm s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Ymt s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:Ydn t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd3i s t hp reg(old++pre)r post Group Unique Dom Byte(Ywu s t r hp ret Live(proj1 M)ArgR Run)New)). }
pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(Y6r s t bs _ old 80 Dom ltac:(lia)Yf0G);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(Y6r s t tx _ fresh 72 Dom ltac:(lia)Yf0H);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold Yn in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_&Protect&_).
assert(RstV:YaB t hp st).
{ destruct Rst as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(Ywu s t r hp ret Live(proj1 M)ArgR Run).
intros(c&k&Hit&Cont).
pose proof(Protect c k b len(or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold YU,YD in*;lia. }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st))).
{ rewrite(YbU(Yag true)_(YbM _ 10)(Yh guestFn_htab_del)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Storage:Yjp t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybl t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).
assert(Eo:old'=old).
{ refine(eq_sym(YtW t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(YtW t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }
split.
- split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+exact(Yf0r s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
+exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
- split.
+split.
*apply(Ysb s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YD in*;lia].
*apply(Yic s t tx Fields).
intros q J;pose proof(Yf0H q J);unfold Yl;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YD;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf0l head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
Lemma YY2 off:List.In off[16;32;48;64] ->exists spec,List.In spec tx_rows/\~List.In(record_offset spec)[8;24;40;56] /\record_offset spec=off.
Proof.
intros[<-|[<-|[<-|[<-|[]]]]].
- exists(Build_record_table 16 20 24 32).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 32 20 24 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 48 32 32 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 64 52 56 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
Qed.
End Qb90.
Module Qb91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qau Qae QZ QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QCK QnT Qm5.
Import SourceSemantics.
Import QN QQ QZ Qae.
Local Opaque evaluate Yi.
Import QaR QcF QbE QcU Qb90 QjJ Qab.
  Lemma Yf1E {F}(en fin:state 64 F)bs tx msg fence first owns b len tab key rv hp r:Y7 en bs tx msg fence first owns ->owns b len ->mapped en ->Yn en hp ->Yo r=tab ->YaT en hp r -> ((exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab) \/ (forall c k,YV r c k ->YU b len c k)) ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->forall a,YD b len a ->memory fin a=memory en a.
Proof.
intros(h&old&fresh&warm&H&_&Lim&_&_&_&_&_&_&_&_&Tx&_&Gr&_&Bounds)O M P Addr(Ready&_)Hit T K Run a A.
unfold Yn in H,P;rewrite P in H;injection H as<-.
assert(Clear:forall c k,YV r c k ->YU b len c k).
{ destruct Hit as[(off&Ioff&Slot)|Cl];[|exact Cl].
destruct(YY2 off Ioff)as(spec&Tin&Mut&Eq);subst off.
destruct(Ybv en tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Gr item I)as(R&Apart).
assert(item=r)by(apply(Yba en hp hp item r R Ready);congruence).
subst item;intros c k Seg;exact(Apart b len c k O Seg). }
rewrite<-Addr in T.
destruct Run as[Del|(v&V&SetRun)].
- apply(Ywu en fin r hp rv Ready(proj1 M)T Del).
intros(c&k&HitSeg&W);pose proof(Clear c k HitSeg);unfold YD,YU in*;lia.
- apply(YJv en fin hp r key v rv a Ready P Lim M T K V SetRun).
destruct(Bounds b len O)as(L&N&E).
exists b,len;split;[exact L|split;[exact N|split;[exact E|split;[|exact A]]]].
apply(proj1(YfV(fun b' len'=>b'=b/\len'=len)r));[|auto].
intros b' len' c k[-> ->];exact(Clear c k).
Qed.
Import Qx2 QazL.
Definition Yf1F {F}(x:state 64 F)tx log b len:=forall e w en snap count hp r v,Yj e=Yj x ->Ya e(strlit "snap")snap ->eval(set_locals(locals e)x)YeYR=Some(ValWord snap) ->witer QnT.journal_guard journal_body e w ->eval w QnT.journal_guard=Some(ValWord v) ->v<>n2w 0 ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Yl w(YhU log(count-n2w 1)%w)0=Word(Yo r) ->Yn en hp ->YaT en hp r ->Yaw r=32 -> ~(exists off,List.In off[16;32;48;64] /\Yl en tx off=Word(Yo r)) ->forall c k,YV r c k ->YU b len c k.
Definition Yf1G {F}(x y:state 64 F)bs tx msg fence first log:=forall owns,Y7 x bs tx msg fence first owns ->forall b len,owns b len ->Yf1F x tx log b len ->forall a,YD b len a ->memory y a=memory x a.
Lemma Yf1H {F}(x y z:state 64 F)bs tx msg fence first log:Yj z=Yj y ->Yf1G x y bs tx msg fence first log ->Yf1G x z bs tx msg fence first log.
Proof.
intros Same Keep owns Rx b len O Clear a A.
rewrite(f_equal(@memory 64 F)Same:memory z=memory y);exact(Keep owns Rx b len O Clear a A).
Qed.
Lemma Yf1I {F}(x y:state 64 F)bs tx msg fence first log:Yj y=Yj x ->Yf1G x y bs tx msg fence first log.
Proof. intros Same owns Rx b len O Clear a A;exact(f_equal(fun z:state 64 F=>memory z a)Same). Qed.
End Qb91.
Module QUn.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN Qab QJ QaJ Qae.
Open Scope N_scope.
Import Qbi Qbm Qa0 Qa9 QaT.
Import QaR QaJ Qat Qae.
  Theorem Yf1J {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):Y7 s bs tx msg fence first owns -> (forall hp old fresh warm,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall r,List.In r((old++fresh)++warm) ->Yau X r) -> (forall b len,X b len ->88<=w2n b/\24<=len/\forall hp,Yn s hp ->w2n b+len<=w2n hp) ->Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds)Apart Inside.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|split;[exact ND|]].
- intros r I;destruct(proj1 G r I)as(R&A);split;[exact R|].
intros b n c k[O|Xx]Seg;[exact(A b n c k O Seg)|exact(Apart h os fs ws H Bl Tr Wa G r I b n c k Xx Seg)].
- intros b n[O|Xx];[exact(Bounds b n O)|destruct(Inside b n Xx)as(L&S&E);exact(conj L(conj S(E h H)))].
Qed.
End QUn.
Module QbZ.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QeR Qab Qae Qad.
Open Scope N_scope.
Import QaR Qae QUn QqA Qnc.
Definition Ycb {F}(x y:state 64 F)bs tx msg fence first:=forall owns,Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns.
Lemma Ya0 {F}(x y:state 64 F)bs tx msg fence first:Yj y=Yj x ->Ycb x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(Yji x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- intros k _;now rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
- intros a _;now rewrite(f_equal(@memory 64 F)Same:memory y=memory x).
Qed.
Lemma Yi6 {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first X ->Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
apply(Yf1J s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I.
assert(E1:old=os).
{ apply(Yif s hp h bs _ _ _ L1 Bl);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yif s hp h tx _ _ _ L2 Tr);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yif s hp h msg _ _ _ L3 Wa);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)).
- intros b len O;destruct(Bounds b len O)as(L&K&E);split;[exact L|split;[exact K|]].
intros hp P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact E.
Qed.
Import Q4X QnT.
Lemma Yfr {F}(x y z:state 64 F)bs tx msg fence first:Ycb x y bs tx msg fence first ->Ycb y z bs tx msg fence first ->Ycb x z bs tx msg fence first.
Proof. intros A B owns R;exact(B owns(A owns R)). Qed.
Lemma Yf1K {F}(x y:state 64 F)bs tx msg fence first(count:word 64):Yj y=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock x)) ->Ycb x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(Yji x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- assert(Gl:globals y=globals x|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Same).
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Same)).
Qed.
Lemma Y3x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h stop os fs ws:Yhe s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Yn t stop ->aligned 3 stop ->w2n h<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->Ycb s t bs tx msg fence first.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G&_)P Al Span BG TG D B LK owns R.
refine(YexI s t bs tx msg fence first h stop owns R H P Al Span BG TG D B _).
intros old fresh warm L1 L2 L3 Gr.
assert(E1:old=os).
{ apply(Yif s h h bs _ _ _ L1 Bl);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yif s h h tx _ _ _ L2 Tr);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yif s h h msg _ _ _ L3 Wa);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact LK.
Qed.
End QbZ.
Module QYv.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaD QuP QpN QaJ QajI Qau Qat QsA Qae QcU.
Import QZ QT QU QQ Qhl QaT Qad.
Open Scope N_scope.
Import QhM QKw Qa9 QpN QsA.
Definition YLv(hp:word 64)r key:=let a:=table_arrays_at r in YpU(Yo r)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r)key(Yaw r).
Lemma Yf1L hp stop r key:YLv hp r key ->w2n hp<=w2n stop ->YLv stop r key.
Proof.
intros(Foot&End&Apart)Grow;split;[|split;[lia|exact Apart]].
intros addr Word;destruct(Foot addr Word);split;[lia|assumption].
Qed.
Lemma Yf1M {F}(t:state 64 F)stop r keys nodes order key:let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in YpU(Yo r)keys(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r)key(Yaw r) ->w2n keys<=w2n stop ->YaT t stop q ->YLv stop q key.
Proof.
intros a q(Foot&End&_)Grow((Base&Width&Str&Min&Ak&An&Ao&Roof&pos&next&live&slots&Lay&Rest) &Shape).
split.
- intros addr Word;destruct(Foot addr Word)as(B&H);split;[lia|exact H].
- split;[change(w2n key+Yaw r<=w2n stop);lia|].
exact(Yblt t(Yo q)keys nodes order pos(Yaw q)(table_stride q)(Yde(table_arrays_at q))key Lay Foot End).
Qed.
Theorem Yf1N {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YLv hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ YLv stop target key/\Yo target=Yo r/\ Yaw target=Yaw r/\YaT t stop target/\ Yak t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Q Map T K V Run.
apply(Ydak s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(fun stop target=>YLv stop target key)Tables Member Field Ready Ptr Align Limit);try assumption.
- intros;apply(Yf1L hp);assumption.
- destruct(YeIx s t hp r key value ret Ready Ptr Align Limit Q Map T K V Run)as[Same|(ns&ord&stop&Next&Al&Grown)];[now left|].
destruct(YqA s t hp ret Map Ptr Align Limit Run)as(_&top&H&_&Span).
unfold Yn in H,Next;rewrite Next in H;injection H as<-.
right;exists ns,ord,stop;exact(conj Next(conj Al(conj Grown(Yf1M t stop r hp ns ord key Q(proj1 Span)Grown)))).
Qed.
End QYv.
Module QZn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QhP Qat Qau Qae Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaJ QaD QcF.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q0I QqA QcU QNc Qb54.
Definition undo_key {F}(s:state 64 F)(dst key:word 64):=exists hp r,Yn s hp/\Yo r=dst/\YaT s hp r/\Y1C hp r key.
Lemma Yf1O {F}(s:state 64 F)dst key hp r:undo_key s dst key ->Yn s hp ->Yo r=dst ->Ybl s hp r ->YaT s hp r/\Y1C hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Yba s h hp q r(proj1 R)I);congruence).
unfold Yn in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Import QYv.
Definition Yf1P {F}(s:state 64 F)(dst key:word 64):=exists hp r,Yn s hp/\Yo r=dst/\YaT s hp r/\YLv hp r key.
Lemma Yf1Q {F}(s:state 64 F)dst key hp r:Yf1P s dst key ->Yn s hp ->Yo r=dst ->Ybl s hp r ->YaT s hp r/\YLv hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Yba s h hp q r(proj1 R)I);congruence).
unfold Yn in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Lemma Yf1R {F}(s:state 64 F)dst key:undo_key s dst key ->Yf1P s dst key.
Proof.
intros(hp&r&H&A&R&Q);exists hp,r;exact(conj H(conj A(conj R(YeJg hp r key Q)))).
Qed.
Theorem Yf1S {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->Yf1P s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaU s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybl s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Tin Supported D ArgD Key Val Run.
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(Yf1Q s dst key hp target Supported Ptr ltac:(congruence)Rt)as(Rq&J).
assert(Ne:forall q,List.In q(front++tail) ->Yo target<>Yo q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo front)(map Yo tail)(Yo target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YDc s hp owns _(target::front++tail) (fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Yes9 s t hp owns target(front++tail)key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Ready&Members&Keep).
pose proof(YDc t top owns _ _(fun r=>proj1(middle_members front tail(Yd7 target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yif s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YEl s t ret M Run)as Gl.
exists top,old,(pre++Yd7 target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YYc t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++Yd7 target arrays::post))++warm=front++Yd7 target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
Theorem Yf1T {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->undo_key s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaU s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybl s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M R Spec K.
exact(Yf1S s t bs tx msg fence first spec dst key value ret owns Bs Tx Fence M R Spec(Yf1R s dst key K)).
Qed.
End QZn.
Module Qb92.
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
Import QN QT QU QQ Qae QaT QZ Qbi Qat Qa0 QaD QaJ Qhl Qb8s Qsd QcF QcU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbZ QZn QkM.
Lemma Yf1U {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab -> (exists h row,Yn s h/\Yo row=tab/\YaT s h row) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Ycb s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot(hq&row&Hq&Erow&Trunc)Arg Run X Rx.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(Yi6 s bs tx msg fence first base X Rt Rx)as Tables.
apply(Yen t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaU s tx spec r ->Ybl s hp r ->YEv s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Yba s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yf0q s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
exact After.
Qed.
Lemma Yf1V {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->undo_key s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ycb s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot Target T K V Run X Rx.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(Yi6 s bs tx msg fence first base X Rt Rx)as Tables.
apply(Yen t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
exact(proj1(Yf1T s t bs tx msg fence first spec tab key value ret owns BsO TxO FenceO M Tables Spec Target Slot T K V Run)).
Qed.
End Qb92.
Module Qb93.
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
Import Qat Qbi QbO Qa0 Qc2 Qau QfS Qae QaJ QBX QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB Qbh QiN QdO Qbm QbE Qdq QoW Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN QQ QbO Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 Qyq.
Theorem Yf1W {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:mapped s ->YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n tx ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=ceiling ->memory t a=memory s a) ->w2n tx+72<=ceiling ->List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s hp r) -> (forall r,List.In r(os++fs) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->YFP t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write TxLow Bl Tr Ready0 RowWords.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(old=os).
{ apply(YtW s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(YtW s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,YeW s hp dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof(proj1 Reads b len Piece);apply Write;lia. }
assert(Ix:YaB t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(Cap b len Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YlZ s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeDn s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qb93.
Module Qb94.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qad QcC Qau QaT Qab Qb5 QaJ Qae Q0l QcF Qat.
Import Qyq Qas Qa9.
Import Qb8k Qb93 Q4X QeR QQ.
  Theorem Yf1X {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:mapped s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n fence ->memory t a=memory s a) -> (forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Lay Hst Al Span BG TG Ac Names Dom Be Early LK.
pose proof Lay as(Hs&AlL&LimL&BsTx&TxEnd&FM&MF&FH&_&_&L1&L2&L3&GrL&_).
assert(RL:forall r,List.In r((old++fresh)++warm) ->Ybl s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- apply(YexI s t bs tx msg fence first hp top owns Rt Hs Hst Al Span BG TG Dom Be).
intros o f w O1 F1 W1 G1 a A.
assert(RC:forall r,List.In r((o++f)++w) ->Ybl s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(YtW s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(YtW s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(YtW s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w;exact(LK a A).
- assert(Ready:forall r,List.In r(old++fresh) ->Ybl s hp r)by(intros r I;apply RL;apply in_or_app;now left).
split.
+apply(Yf1W s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst(proj1 Span)ltac:(lia)BsTx Ac(Names false)Dom Be Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;apply LK;right;right;right;exists r,b,len;split;[apply in_or_app;now left|exact(conj Seg C)].
+assert(h=hp)by(unfold Yn in H,Hs;rewrite Hs in H;now injection H);subst h.
assert(RstV:YaB t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold YD in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct(Ysg s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK)as(_&_&_&_&_&_&_&_&_&_&Bv&Tv&_&Gr&_).
assert(Rv:forall r,List.In r(old++fresh) ->Ybl t top r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(YtW t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(YtW t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End Qb94.
Module Qb95.
Import Qb8r Qb8q QbZ.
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
Import Qaa QN QT QU QQ Qae QZ Qat Qau QaD Qb3 Qpl Qm5 QaJ Qas Qb5 Qyq QnJ Qa4 QA1 QdB.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QDW Qve Qb94 QzU QnT Qyg Qab QqV QH0 QeR.
Theorem Yf1Y {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab ret:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->YsC w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Yj s=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->YgF prior tab ->w2n msg+176<=w2n tab ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t/\Ycb s t bs tx msg fence first.
Proof.
intros builder G M(Inv& (Warm0&Fields) &Old) (_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame Registered Above T Run.
destruct(Cv tab Registered)as(r&Ir&Addr).
destruct(YE6 w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready&Apart).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yn s hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Ysg w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:Ybl s hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt w s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T,Above.
pose proof(Ywu s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:Yn t hp)by(unfold Yn in*;rewrite(QqV.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;apply Writes;intros(c&k&Seg&Cin).
pose proof(Ymk s hp r c k Rs Seg);unfold YD in Cin;lia. }
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c&k&Seg&Cin).
destruct(YeXM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&_&_&_&Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YU,YD in*;lia. }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_del)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
2:{ refine(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al(conj(N.le_refl _)Lim)_ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(Yf1X s t bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp hp old fresh warm M Inv Layen Ht Al(conj(N.le_refl _)Lim)_ _ _ _ D B _ LK).
+apply Keys;now left.
+apply Keys;right;now left.
+apply Keys;cbn;tauto.
+intros flag;apply Keys;destruct flag;cbn;tauto.
+intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Ysb s t msg ltac:(lia));[intros a C;apply Early;unfold YD in C;lia|exact Warm0].
*apply(Yic s t tx Fields).
intros q J;pose proof(Yf0H q J);unfold Yl;apply Early;rewrite Yq by lia;lia.
+intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(Yf0l head bs pl rows n log bo arr builder tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
rewrite<-(Old x E);apply Writes;intros(c&k&Seg&Cin).
pose proof(Apart b len c k(or_introl(or_introl(or_introl Rg)))Seg)as Sp;unfold YU,YD in*;lia.
Qed.
End Qb95.
Module Qb96.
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
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import SourceSemantics.
Local Opaque guestAst.
Import QgU Qau QdQ.
Definition Yf1Z(bs b:word 64)(n:N):=w2n b+n<=w2n bs.
Lemma Yf1a {F}(s:state 64 F)bs tab keys nodes ord pos size stride cap:w2n bs<=w2n tab ->YdN s tab keys nodes ord pos size stride cap ->Yxb(Yf1Z bs)tab stride keys nodes ord cap.
Proof.
intros Low((N0&O&H) &K&N1&Rest)b n Bound.
unfold Yf1Z in Bound;unfold YoY,YU;repeat split;left;lia.
Qed.
End Qb96.
Module Qb97.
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
Import Qat QaJ QYL Qhl Qau Qs2 Qb96.
Theorem Yf1b {F}(s t:state 64 F)hp r key value ret base bytes cell:Ybl s hp r ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(Yo r) ->YD base bytes cell ->memory t cell=memory s cell.
Proof.
intros Ready Heap Limit M T K V Run Low Len Below Own.
pose proof Ready as(B&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Rest).
pose proof Lay as((NF&NO&Bound) &KL&KN&_).
apply(Ylk s t hp r key value ret Ready Heap Limit M T K V Run base bytes cell Low Len ltac:(lia));[|exact Own].
exact(Yf1a s(Yo r) (Yo r)_ _ _ pos _ _ _(N.le_refl _)Lay base bytes Below).
Qed.
End Qb97.
Module Qb98.
Import Base Classical.
Import words alignment.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qwl.
Open Scope N_scope.
Import combin.
Import QbI Qbb.
Local Opaque evaluate Yi.
Lemma Yf1c(addr:word 64)dm(Outside:~dm addr)ws:forall dst m m',mem_stores dst ws dm m=Some m' ->m' addr=m addr.
Proof.
induction ws as[|w ws IH];intros dst m m' E;cbn[mem_stores]in E;[injection E as<-;reflexivity|].
unfold mem_store in E;destruct(classical_dec _)as[Ok|Bad]in E;[|discriminate].
rewrite(IH _ _ _ E),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[contradiction|reflexivity].
Qed.
Lemma Yf1d {F}(s t:state 64 F)e e0 r addr: ~memaddrs s addr ->evaluate(Store e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[val|];try solve[injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[exact(Yf1c _ _ Out _ _ _ _ Put)|reflexivity].
Qed.
Lemma Yf1e {F}(s t:state 64 F)e e0 r addr: ~memaddrs s addr ->evaluate(StoreByte e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[[[w]| |]|];try solve[injection E as<- <-;reflexivity].
unfold mem_store_byte in E;destruct(memory s(byte_align dst));destruct(classical_dec _)as[InD|]in E;injection E as<- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[subst addr;contradiction|reflexivity].
Qed.
Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Layout:~memaddrs start addr.
Lemma Yf1f(x:prog 64*state 64 F):reached root start(fst x)(snd x) ->YqZ(fst x)=true ->forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x)addr.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Reach Q r t E.
pose proof(YN _ _ Code _ _ Reach)as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH(q,u) (YPw _ _ _ _ Step) (reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
assert(Outside:~memaddrs st addr)by(rewrite(YbH _ _ _ _ Reach);exact Layout).
clear IH.
destruct p;try solve[exact(f_equal(fun m=>m addr) (YaeV _ _ _ _ _ _ E))|exact(f_equal(fun m=>m addr) (YaxM _ _ _ _ _ _ _ E))|exact(Yf1d _ _ _ _ _ _ Outside E)|exact(Yf1e _ _ _ _ _ _ Outside E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;apply bool_decide_spec in Q;subst;exact(f_equal(fun m=>m addr) (YaeW _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x in E end];injection E as<- <-;destruct v;reflexivity].
- destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B).
- destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ L)as D.
destruct o;[injection E as<- <-;exact D|rewrite(Desc _ _(seq_right_run _ _ _ _ L)_ _ E);exact D].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
all:refine(eq_trans(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)_ _ E)D);auto.
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as<- <-;exact D].
+destruct(negb _)in E;[injection E as<- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as<- <-;exact D].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;destruct k;exact D.
+destruct o as[[dst[[label[key body]]|]]|];try solve[injection E as<- <-;exact D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ _ E)D).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o as[[]|];try solve[injection E as<- <-;exact D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(eq_trans(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail)D).
Qed.
End Footprint.
Theorem Yf1g {F}(s t:state 64 F)p r a:code s=Yi ->~memaddrs s a ->YqZ p=true ->evaluate(p,s)=(r,t) ->memory t a=memory s a.
Proof. intros C Out Q E;exact(Yf1f p s a C Out(p,s)(reached_root _ _)Q r t E). Qed.
End Qb98.
Module Qb99.
Import Qb8r Qb8q QbZ.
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
Import Qaa QN QT QU QQ Qae QZ Qat Qau QaD Qb3 Qpl QaJ Qas Qb5 Qyq QnJ Qa4 QA1 QdB.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QDW Qve Qb94 QzU QnT Qyg Qab QeR QCK QsA Qb97 Qb98 QbI Qkl Qfj.
Theorem Yf1h {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key value ret:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->YsC w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Yj s=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->YgF prior tab ->w2n msg+176<=w2n tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t/\Ycb s t bs tx msg fence first.
Proof.
intros builder G M(Inv& (Warm0&Fields) &Old) (_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame Registered Above T K V Run.
destruct(Cv tab Registered)as(r&Ir&Addr).
destruct(YE6 w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready&Apart).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yn s hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Ysg w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:Ybl s hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt w s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T,Above.
destruct(YqA s t hp ret M Hen Al Lim Run)as(Names&top&Ht&Alt&Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(Yf1b s t hp r key value ret(n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(YDy a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(Yf1g s t _ _ a(proj1 M)Bad(YaxL _ _ _ _ setter_decl)Run). }
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(YJv s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(YeXM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&Lb&Ln&Eb&Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YfV _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_set)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
2:{ refine(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(Yf1X s t bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+apply Keys;now left.
+apply Keys;right;now left.
+apply Keys;cbn;tauto.
+intros flag;apply Keys;destruct flag;cbn;tauto.
+intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+split.
*apply(Ysb s t msg ltac:(lia));[intros a C;apply Early;unfold YD in C;lia|exact Warm0].
*apply(Yic s t tx Fields).
intros q J;pose proof(Yf0H q J);unfold Yl;apply Early;rewrite Yq by lia;lia.
+intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(Yf0l head bs pl rows n log bo arr builder tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
rewrite<-(Old x E);apply(YJv s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:YS bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb&Ln&Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YfV _ r)Apart b len(or_introl O))Within)))).
Qed.
End Qb99.
Module Qb9A.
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
Import QDG QhP Qat Qa9 Qau Qae Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaJ QaD QLc QKz Qax3 QcH Qek.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q0I QqA Qb3f Qsd QcU.
Definition Yf1i {F}(s:state 64 F)(dst:word 64):=forall hp row,Yn s hp ->Yo row=dst ->Ybl s hp row ->YEv s row.
Theorem Yf1j {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In spec tx_rows ->Yf1i s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,owns b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaU s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybl s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&_&CatalogT&_&Strong&_)Tin Supported D Fit Query ArgD Key Val Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(Rq:YaT s hp target)by(exact(conj Rt(Supported hp target Ptr ltac:(congruence)Rt))).
assert(Q:forall x,YcI key(Yaw target)x ->exists b len,Yop owns(front++tail)b len/\YD b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Yemx s t hp owns front target tail key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yif s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YEl s t ret M Run)as Gl.
exists top,old,(pre++Yd7 target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YYc t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++Yd7 target arrays::post))++warm=front++Yd7 target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qb9A.
Module Qb9B.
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
Import QDG QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv Qmu Q78 QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD QLc Qb3 QJq QlO QqA QeX Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcH Q8w QfO Qb4U Qb43 Qk3 Qb9A Qb53 QcU QayF.
Lemma Yf1k {F}(s:state 64 F)tx fs spec dst i:List.Forall2(YaU s tx)tx_rows fs ->List.NoDup(map Yo fs) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->List.In i[8;24;40;56] ->Yl s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows/\ record_offset peer=i).
{ destruct Off as[<-|[<-|[<-|[<-|[]]]]];first[exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity] |exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity] |exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity] |exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer&InP&Eq).
destruct(List.In_nth_error _ _ Member)as(j&J);destruct(List.In_nth_error _ _ InP)as(k&K).
destruct(YFv _ _ _ j spec Bind J)as(u&U& (_&Su) &_).
destruct(YFv _ _ _ k peer Bind K)as(v&V& (_&Sv) &_).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as<-;apply Mut;now rewrite Eq.
Qed.
Theorem Yf1l(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf1i s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,owns b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yo row=dst/\YaT t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply YeZP;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf1j s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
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
assert(Rdy:YaT s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence)RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcI key(Yaw item)x ->exists b len,Yop extended peers b len/\YD b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yaw item<=dimword 64)by congruence.
destruct(Yes8 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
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
End Qb9B.
Module Qb9C.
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
Import QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QU QT.
Open Scope N_scope.
Import Qmu Q78 Qb5 QcC.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD QcF QcC Qb3 QqA QeX Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa4 QZn Qb9B Qb8k QoW Qb54.
Theorem Yf1m {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf1P s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf1S s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yn in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len \/YV st b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf1Q s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YesA s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&Origin&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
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
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaB t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st))).
{ rewrite(YbU(Yag true)_(YbM _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows freshNew).
{ apply(YYc t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(Yif t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yif t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YU in*;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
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
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeDn s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YEl s t ret M Run(Yag false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
Theorem Yf1n {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->undo_key s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M R Spec Mut K.
exact(Yf1m s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M R Spec Mut(Yf1R s dst key K)).
Qed.
End Qb9C.
Module Qb9D.
Import Qb8q.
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
Import Qaa QN QT QU QQ QaT QZ Qa0 Qau Qc2 QbO QaD Qb3 Qas Qyq QnJ QA1 QdB.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QZn Qb9C.
Theorem Yf1o {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab ->Yf1P s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Spec Mut Slot Target T K V Run.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(Yf1m s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns(fun b len O=>O)M Pair Spec Mut Target Slot T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(Ysb s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YD in*;lia].
*apply(Yic s t tx Fields).
intros q J;pose proof(Yf0H q J);unfold Yl;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YD;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf0l head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
Theorem Yf1p {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab ->undo_key s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M R Spec Mut Slot K.
exact(Yf1o head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret M R Spec Mut Slot(Yf1R s tab key K)).
Qed.
End Qb9D.
Module Qb9E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaT Qae QaL Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qau.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qaz Qat QbE QcU QaD.
Import Qul QlN QcF Qfu Qbm Qbi Qec QeR Qau Qko.
Definition YMT {F}(s:state 64 F)bs tx msg:=Ygz s tx(YE bs) /\Yb0 s bs tx/\YjZ s msg 152/\YjZ s msg 160.
Definition Yf1q {F}(s:state 64 F)tx(old warm:list table_instance)r:=List.In r old \/List.In r warm \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r).
Definition Yf1r {F}(s:state 64 F)bs tx msg old fresh warm a:=YD bs 80 a \/YD tx 72 a \/YD msg 176 a \/exists r b len,List.In r((old++fresh)++warm) /\Yf1q s tx old warm r/\YV r b len/\YD b len a.
Lemma Yf1s {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In spec(if blk then block_rows++[YaL]else tx_rows) -> (blk=false ->List.In(record_offset spec)[8;24;40;56]) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yo item) ->YaT s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yf1r s bs tx msg old fresh warm a ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yo item) /\YaT t stop item.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Member Safe base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaU s base)(if blk then block_rows++[YaL]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybv s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Yba s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YrR t hp stop q Grow);apply(Yfc s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+left;rewrite ListEq;apply in_elt.
+right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem Yf1t {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->Ygz s tx(YE bs) ->Yb0 s bs tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yf1r s bs tx msg old fresh warm a ->memory t a=memory s a) ->Ygz t tx(YE bs) /\Yb0 t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yn in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Yf1s s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto)ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(Yf1s s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a G(or_introl eq_refl)ltac:(intros;cbn;tauto)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(Yf1s s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate)ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
Lemma Yf1u {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->List.In off[152;160] ->YjZ s msg off -> (forall a,Yf1r s bs tx msg old fresh warm a ->memory t a=memory s a) ->YjZ t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H&_&_&_&_&_&MF&FH&_&_&_&_&W&Gr&_).
apply(YecR s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows/\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd YaL message_access_rows)|exists(List.hd YaL(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec&In&E).
destruct(Ybv s msg _ _ spec W In)as(pre&q&post&Eq& (_&Sq) &_).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(Yba s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.
Theorem Yf1v {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->YMT s bs tx msg -> (forall a,Yf1r s bs tx msg old fresh warm a ->memory t a=memory s a) ->YMT t bs tx msg.
Proof.
intros Lay P Grow D B(Cache&Idx&Aa&Ak)K.
destruct(Yf1t s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C&I).
split;[exact C|split;[exact I|split]].
- exact(Yf1u s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B(or_introl eq_refl)Aa K).
- exact(Yf1u s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B(or_intror(or_introl eq_refl))Ak K).
Qed.
End Qb9E.
Module Qb9F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qau QbE QZ QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaJ QaD.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb9B Qb9E Qb90 QDW QeR Qyg Qbh.
Import SourceSemantics.
Import QN QZ.
Local Opaque evaluate Yi.
Definition Yf1w {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first old fresh warm b len:=YS bs pl rows n bo arr tx log builder fence first b len \/exists q,List.In q((old++fresh)++warm) /\Yf1q s tx old warm q/\YV q b len.
Lemma Yf1x {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior inners tab:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yv0 s bs pl rows n bo arr tx log builder msg fence first inners -> (forall p,YgF prior p ->exists q,List.In q inners/\Yo q=p) -> ((exists off,List.In off[16;32;48;64] /\Yl s tx off=Word tab) \/YgF prior tab) ->exists r,Yo r=tab/\Ybl s hp r/\ Yau(Yf1w s bs pl rows n bo arr tx log builder fence first old fresh warm)r.
Proof.
intros Lay Ext Cv[(off&Ioff&Slot)|Rg].
- destruct(YY2 off Ioff)as(spec&Tin&Mut&Eq);subst off.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&ND&_).
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as ->.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
exists item;split;[reflexivity|split;[exact(proj1(proj1 Gr item I))|]].
intros b len c k[Own|(q&J&Peer&Seg)]Hit;[exact(proj2(proj1 Gr item I)b len c k Own Hit)|].
refine(proj2 Gr item q I J _ b len c k Seg Hit).
pose proof ND as Nd;rewrite map_app in Nd;apply NoDup_app_remove_r in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
assert(Ne:List.In q(old++pre++post++warm) ->Yo item<>Yo q).
{ assert(L:(old++fresh)++warm=(old++pre)++item::(post++warm))by(rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite L,map_app in ND;cbn[map]in ND.
intros In E;apply(List.NoDup_remove_2(map Yo(old++pre))(map Yo(post++warm))(Yo item)ND).
rewrite<-map_app,E;apply in_map;rewrite<-app_assoc;exact In. }
destruct Peer as[O|[W|(i&Off&Same)]].
+apply Ne;apply in_or_app;now left.
+apply Ne;repeat(apply in_or_app;right);exact W.
+intros SameAddr;apply(Yf1k s tx fresh spec(Yo item)i Tx Nd Tin Mut Slot Off);now rewrite SameAddr.
- destruct(Cv tab Rg)as(r&I&Addr).
destruct(YE6 s bs pl rows n bo arr tx log builder msg fence first inners r Ext I hp old fresh warm Lay)as(R&A).
exists r;split;[exact Addr|split;[exact R|]].
intros b len c k[Own|(q&J&_&Seg)]Hit;apply(A b len c k);[left;exact Own|exact Hit|right;exists q;auto|exact Hit].
Qed.
Lemma Yf1y {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yf1r s bs tx msg old fresh warm a ->exists b len,Yf1w s bs pl rows n bo arr tx log builder fence first old fresh warm b len/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YD b len a.
Proof.
intros Lay D;pose proof Lay as(_&_&_&_&_&FM&MF&_&_&_&_&_&_&Gr&_&Bounds).
destruct D as[B|[T|[M|(q&b&len&J&Peer&Seg&C)]]].
- assert(O:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
exists bs,80;destruct(Bounds _ _ O)as(L&K&U);exact(conj(or_introl O)(conj L(conj K(conj U B)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
exists tx,72;destruct(Bounds _ _ O)as(L&K&U);exact(conj(or_introl O)(conj L(conj K(conj U T)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
exists fence,(w2n first-w2n fence);destruct(Bounds _ _ O)as(L&K&U).
refine(conj(or_introl O)(conj L(conj K(conj U _))));unfold YD in*;lia.
- pose proof(proj1(proj1 Gr q J))as(L&W&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exists b,len;split;[right;exists q;auto|exact(conj Lb(conj Ln(conj Eb C)))].
Qed.
End Qb9F.
Module Qb9G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qau Qae Qaa QZ QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaJ.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb9E QzU Qyg QCK Qpl QnT QqV Qm5 QsA.
Import SourceSemantics.
Import QN QQ QZ Qaa Qae.
Local Opaque evaluate Yi.
Import Qab Qb9F Qul Qec Qb8z.
Lemma Yf1z {F}(s t:state 64 F)bs tx msg:Yj t=Yj s ->YMT s bs tx msg ->YMT t bs tx msg.
Proof.
intros Fr(C&I&A&K).
split;[exact(Yx2 s t _ _ C(f_equal(@globals 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)(f_equal(@memory 64 F)Fr))|].
exact(conj(Yek s t bs tx Fr I)(conj(Yf1A s t msg 152 Fr A)(Yf1A s t msg 160 Fr K))).
Qed.
Theorem Yf20 {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:YsC w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->mapped en ->YMT w bs tx msg -> ((exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab) \/YgF prior tab) ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->YMT fin bs tx msg/\(forall i,i=152 \/i=160 ->Yl fin msg i=Yl w msg i).
Proof.
intros(_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame M Reads Tr T K Run.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yn en hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold Yl in Tr;rewrite Mem in Tr.
destruct(Yf1x w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab Lay Ext Cv Tr)as(r&Addr&Ready&Apart).
assert(Rs:Ybl en hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt w en hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T.
assert(Keep:forall a,Yf1r w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite<-Mem.
destruct(Yf1y w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)as(b&len&R&Low&Sz&End&C).
destruct Run as[Del|(value&V&SetRun)].
- apply(Ywu en fin r hp rv Rs(proj1 M)T Del).
intros(c&k&Hit&Cont);pose proof(Apart b len c k R Hit);unfold YU,YD in*;lia.
- apply(YJv en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(YfV _ r)Apart b len R)C)))). }
split.
- destruct Run as[Del|(value&V&SetRun)].
+destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
assert(P:Yn fin hp)by(unfold Yn;rewrite(QqV.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(Yf1v w fin bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay P(N.le_refl _) (eq_trans D Dom)(eq_trans B Byt)Reads Keep).
+destruct(evaluate_invariants _ _ _ _ SetRun)as(D&_&B&_).
destruct(YqA en fin hp rv M Hen Al Lim SetRun)as(_&top&P&_&Span).
exact(Yf1v w fin bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P(proj1 Span) (eq_trans D Dom)(eq_trans B Byt)Reads Keep).
- intros i J;unfold Yl;apply Keep;right;right;left;unfold YD;pose proof(w2n_lt hp);destruct J as[->| ->];rewrite Yq by lia;lia.
Qed.
End Qb9G.
Module Qup.
Import Qb8r Qb8q Qb55 Qb91 QaS QjR QqV QbZ Qb92 QaR.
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
Import QN QQ QA1 Qas QT Qb8k Q1J QtD Qdu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QZ QU Qab QzU Qb51 QUD Qx2 QaE QHX Qb50 QaD Qno QPi Qd0 QjJ QJ QnT Qdz QcU QNc QLU Qat Qae Qyg Qb90 Qb95 Qb99 Qb9D Qad QDU Qks Qm5 QqV Qau QaR Qa4.
Definition Yk4 {F}(x y:state 64 F):= (forall a,w2n Yy<=w2n a ->memory y a=memory x a) /\ (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\memaddrs y=memaddrs x/\ (forall low,YaJ low(globals x) ->YaJ low(globals y)).
Lemma Ynq {F}(s t:state 64 F):Yj t=Yj s ->Yk4 s t.
Proof.
intros Same;split.
- intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Same).
- split;[intros k _;exact(f_equal(fun z:state 64 F=>FLOOKUP(globals z)k)Same)|].
split;[exact(f_equal(@memaddrs 64 F)Same)|].
now rewrite(f_equal(@globals 64 F)Same:globals t=globals s).
Qed.
Lemma YpL {F}(s t u:state 64 F):Yk4 s t ->Yk4 t u ->Yk4 s u.
Proof.
intros(A&B&Dom&Mono)(C&D&Dom2&Mono2);split;[intros a L;rewrite(C a L);exact(A a L)|].
split;[intros k K;rewrite(D k K);exact(B k K)|].
split;[now rewrite Dom2|intros low P;exact(Mono2 low(Mono low P))].
Qed.
Import Qb9E Qb9G.
Definition Yr0 {F}(x y:state 64 F)bs tx msg:=YMT x bs tx msg ->YMT y bs tx msg/\ (forall i,i=152 \/i=160 ->Yl y msg i=Yl x msg i).
Lemma YAX {F}(x y:state 64 F)bs tx msg:Yj y=Yj x ->Yr0 x y bs tx msg.
Proof.
intros Same R;split;[exact(Yf1z x y bs tx msg Same R)|].
intros i _;unfold Yl;now rewrite(f_equal(@memory _ _)Same:memory y=memory x).
Qed.
Lemma YBX {F}(x y z:state 64 F)bs tx msg:Yr0 x y bs tx msg ->Yr0 y z bs tx msg ->Yr0 x z bs tx msg.
Proof.
intros A B R;destruct(A R)as(Ry&K);destruct(B Ry)as(Rz&L).
split;[exact Rz|intros i I;now rewrite(L i I),(K i I)].
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Lemma Ycz(s t:state 64 F):Yj t=Yj s ->G s ->G t.
Proof.
intros Same(Pair&Order);split.
- eapply Yf0N;[exact Same|exact Pair].
- exact(Yf0n bs pl bo msg tx head s t(f_equal(@memory _ _)Same)Order).
Qed.
Definition Yf21(en:state 64 F)prior(tab key:word 64):Prop:=exists hp r,Yn en hp/\Yo r=tab/\YaT en hp r/\Y1C hp r key/\ ((exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab) \/ (YgF prior tab/\Yaw r=32/\w2n packet+96<=w2n tab)).
Lemma Yf22(w en:state 64 F)count prior tab key:YsC w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YUH(w2n packet+96)prior ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n(count-n2w 1)%w<w2n count ->Yl w(YhU log(count-n2w 1)%w)0=Word tab ->Yl w(YhU log(count-n2w 1)%w)8=Word key ->Yx1 w tx address prior tab key ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Yf21 en prior tab key.
Proof.
intros(n0&L&N&_& (hp&outer&members&Reg&_&Id&Dir&_&Keys&Inner) &_&_&OH&_)Floor Count Lt Tab Key Known Frame.
rewrite Count in N;injection N as<-.
destruct Dir as(_&Slot&_&_&H&_&_&_& (Ro&_&Rows&_) &_).
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)Frame).
assert(Be:be en=be w)by exact(f_equal(@be _ _)Frame).
assert(Hp:Yn en hp).
{ unfold Yn;rewrite(f_equal(@globals _ _)Frame:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact H. }
assert(Region:forall r,Ymi w log(w2n count)hp r ->Yo r=tab ->Y1C hp r key).
{ intros r R Eq;destruct(R _ Lt ltac:(now rewrite Eq))as(k&K&Gk);rewrite Key in K;injection K as<-;exact Gk. }
destruct Known as[(off&I&_&Sl)|[Eq|Rg]].
- destruct(OH hp count H Count off I)as(r&Sr&Tr&_&Hist).
assert(Er:Yo r=tab)by(rewrite Sl in Sr;now injection Sr).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(Yh6 w en hp r Mem Dom Be Tr)|split;[exact(Region r Hist Er)|]]]].
left;exists off;split;[cbn in I|-*;tauto|unfold Yl;rewrite Mem;exact Sl].
- assert(Er:Yo outer=tab)by congruence.
exists hp,outer;split;[exact Hp|split;[exact Er|split;[exact(Yh6 w en hp outer Mem Dom Be Ro)|split;[exact(Region outer Keys Er)|]]]].
left;exists 32;split;[cbn;auto|unfold Yl;rewrite Mem,<-Er;exact(proj2 Slot)].
- destruct(proj2(Reg tab)Rg)as(r&Ir&Er&Width).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(Yh6 w en hp r Mem Dom Be(proj1(Rows r Ir)))|split;[exact(Region r(proj2(Inner r Ir))Er)|]]]].
right;exact(conj Rg(conj Width(Floor tab Rg))).
Qed.
  Theorem Yf23(x ep:state 64 F):mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(Qdz.epilogue_call,x)=(None,ep) ->(G ep/\Ycb x ep bs tx msg fence first) /\Yk4 x ep/\Yr0 x ep bs tx msg/\Yf1G x ep bs tx msg fence first log/\YLa x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Run.
destruct(Y9Y x ep(proj1 M)Run)as[Fr|(e&last&sw&Fe&Snap&ArgSnap&W&Stop&Fl)].
- exact(conj(conj(Ycz x ep Fr Gx)(Ya0 x ep bs tx msg fence first Fr))(conj(Ynq x ep Fr)(conj(YAX x ep bs tx msg Fr)(conj(Yf1I x ep bs tx msg fence first log Fr)(pass_frame x ep log Fr))))).
- enough(End:(G last/\Ycb x last bs tx msg fence first) /\Yk4 x last/\Yr0 x last bs tx msg/\Yf1G x last bs tx msg fence first log/\YLa x last log).
{ destruct End as((Gt&Pres) &Prot&R&Words&Pass).
exact(conj(conj(Ycz last ep Fl Gt)(Yfr x last ep bs tx msg fence first Pres(Ya0 last ep bs tx msg fence first Fl)))(conj(YpL x last ep Prot(Ynq last ep Fl)) (conj(YBX x last ep bs tx msg R(YAX last ep bs tx msg Fl))(conj(Yf1H x last ep bs tx msg fence first log Fl Words)(YesH x last ep log Fl Pass))))). }
pose proof(Ycz x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(Yj e));rewrite Fe;exact M).
destruct(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x e Fe Lx)as(prior& (rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv) &Floor).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last/\(G last/\Ycb x last bs tx msg fence first) /\Yk4 x last/\Yr0 x last bs tx msg/\Yf1G x last bs tx msg fence first log/\YLa x last log)by exact(proj2 Post).
pose proof(Ynq x e Fe)as Pe.
pose proof(YAX x e bs tx msg Fe)as Re.
pose proof(Ya0 x e bs tx msg fence first Fe)as PeR.
pose proof(Yf1I x e bs tx msg fence first log Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Stop Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw& (Gw&Pres) &Pw&Rw&KeepW&PassW).
pose proof(Yes5 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me ltac:(lia)Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets&_).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfU journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(YI _ _ _ _ B Mw)|].
destruct(Yapn w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeJr(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhU log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhU log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply Ycz;[exact FrEn|].
eapply YwU;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(Yf22 w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(YesH x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW&Keep).
destruct Target as(h&rr&Hh&Addr&Row&Zone&_).
pose proof(proj1(proj1 Gx))as(h0&os&fs&ws&P0&_&Lim0&_).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw&Hw&Lhw&_).
assert(Hen:Yn en hw).
{ unfold Yn;rewrite(f_equal(@globals _ _)FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold Yn in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1&os1&fs1&ws1&P1&_&_&_&TxEnd&FM&MF&FH&_).
assert(h1=h)by(unfold Yn in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(YesG w en fin log b len extra tab count h rr key rv GrW Lo Sz ltac:(pose proof(FitB h0 P0);lia)Low ltac:(lia)Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K ltac:(destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right];exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]))as(GrF&Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
apply(Yf1H x fin u bs tx msg fence first log FrU).
intros owns Rx b len Ob Clear a A.
pose proof(Yf1K w en bs tx msg fence first count FrEn owns(Pres owns Rx))as Ren.
rewrite<-(KeepW owns Rx b len Ob Clear a A).
rewrite<-(f_equal(@memory 64 F)FrEn:memory en=memory w).
destruct Target as(h&rr&Hh&Addr&Row&Zone&Which).
refine(Yf1E en fin bs tx msg fence first owns b len tab key rv h rr Ren Ob Men Hh Addr Row _ T K _ a A).
- destruct Which as[Slot|(Registered&Width&High)];[now left|].
destruct(classic(exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab))as[Yes|No];[now left|right].
exact(Clear e w en sw count h rr wv Fe Snap ArgSnap Wi Guard Nz Count FrEn ltac:(now rewrite Addr)Hh Row Width ltac:(now rewrite Addr)).
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]. }
refine(YBX x fin u bs tx msg _(YAX fin u bs tx msg FrU)).
apply(YBX x w fin bs tx msg Rw);intro R.
refine(Yf20 w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv LiveW FrEn Men R _ T K _).
- destruct Target as(h&rr&Hh&Addr&Row&Zone& [Slot|(Registered&_)]).
+now left.
+now right.
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]. }
refine(YpL x fin u _(Ynq fin u FrU)).
apply(YpL x en fin).
- apply(YpL x w en Pw).
refine(YpL w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ynq _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p&P&Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h&rr&Hh&Addr&Row&_).
pose proof(proj1(proj1 Gen))as(h0&os&fs&ws&P0&_&Lim&_).
assert(h=h0)by(unfold Yn in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite<-Addr in T.
split;[|split].
3:{ destruct Branch as[(At&Eval)|(At&Eval&Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p&P&Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YIQ low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At&Eval)|(At&Eval&Value)].
+intros a A;apply(Ywu en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c&len&Seg&C);pose proof(Yjz en h rr c len Row Seg);unfold YD in C;lia.
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0. }
exact(YOh en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_del)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_set)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
enough(End:G fin/\Ycb en fin bs tx msg fence first).
{ split;[exact(Ycz fin u FrU(proj1 End))|].
apply(Yfr x w u bs tx msg fence first Pres).
apply(Yfr w en u bs tx msg fence first(Yf1K w en bs tx msg fence first count FrEn)).
exact(Yfr en fin u bs tx msg fence first(proj2 End)(Ya0 fin u bs tx msg fence first FrU)). }
pose proof(YpV en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At&Eval)|(At&Eval&Value)].
+destruct Target as(h&r0&Hp&Addr&Row&_& [(off&Ioff&Slot)|(Reg&Width&High)]).
*destruct(YY2 off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf1D head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
exact(Yf1U en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
*exact(Yf1Y head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia)T Eval).
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0. }
pose proof Target as(h&r0&Hp&Addr&Row&Zone& [TxSlot|(Reg&Width&High)]).
*destruct TxSlot as(off&Ioff&Slot).
destruct(YY2 off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf1p head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
exact(Yf1V en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
*exact(Yf1h head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia)T K V Eval).
Qed.
End Restore.
End Qup.
Module Qb9H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbm QZ QT QU Qaa Qsd QQ QcF Qm5 QqV QaJ QaR QN Qau Qat QaT Qae QdB QbE Qa0 Qfu QcU Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yf24 {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop)row tab ret:Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yav s ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Yav t.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)BlockOwn TxOwn Links Member Slot M T Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:Ydn s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
destruct(Fields row Member)as(hr&item&Hi&Si&Live).
unfold Yn in Hi;rewrite H in Hi;injection Hi as<-.
assert(Arg:Ya s(strlit "t")(Yo item))by(congruence).
assert(InItem:List.In item(old++fresh)).
{ destruct(Ybv s tx _ _ row Tx Member)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:item=q)by(apply(Yba s hp hp item q(proj1 Live) (proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
now subst q. }
pose proof(Ywu s t item hp ret(proj1 Live)(proj1 M)Arg Run)as Keep.
assert(W:forall b len x,extra b len ->YD b len x ->memory t x=memory s x).
{ intros b len x O C;apply Keep;intros(addr&size&Target&CellIn).
pose proof(proj2(proj1 Group item InItem)b len addr size O Target)as D.
unfold YU in D;unfold YD in*;lia. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(fun k I=>delete_global_read s t k ret I(proj1 M)Run)as Gl.
assert(P:Yn t hp)by(unfold Yn;rewrite Gl by(cbn;auto);exact H).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;auto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;auto);exact Ts).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
assert(Next:forall r,List.In r(old++fresh) ->YaT s hp r ->exists q,Yo q=Yo r/\Yaw q=Yaw r/\YaT t hp q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
destruct(classic(Yo r=Yo item))as[Eq|Ne].
- assert(E:r=item)by(exact(Yba s hp hp r item(proj1 Tr)(proj1 Live)Eq)).
subst r;destruct(Yd4j s t hp item ret(proj1 Live)(proj2 Live)(proj1 M)Arg Run)as(Deleted&New).
destruct(proj1 Live)as(Base&Width&Wide&_);exact(conj(conj Base(conj Width(conj Wide Deleted)))New).
- apply(Yfc s t hp r Tr Dom Byte).
intros b len x Seg C;apply Keep;intros(addr&size&Target&CellIn).
pose proof(proj2 Group item r InItem I(not_eq_sym Ne)b len addr size Seg Target)as D.
unfold YU in D;unfold YD in*;lia. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(Yic s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(proj2 Tframe);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybv s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Yba s hp hp r q(proj1 Tr) (proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists hp,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yl in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Yba s hp hp br q(proj1 Rb) (proj1(proj1 Group q InQ)));pose proof(proj2 Sb);pose proof(proj2 Sl)as WordQ;change(Yl s bs 72=Word(Yo q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists hp,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yl in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb9H.
Module QQr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap.
Import lemmas.
Import QF7.
Import ProtectedGlobal Qa3C.
Import QAH.
Definition YEq:=match YcRm with DecCall _ _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
End QQr.
Module Qb9I.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvE QQr QaMu.
Theorem Yf25 {F}:@YEX F YEq.
Proof. apply(YcP3 _(@YcP4 F 24));vm_compute;reflexivity. Qed.
End Qb9I.
Module QPO.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvE Qmx QjO QD7.
Lemma Yf26 {F} f args key h: @YEX F h ->@YEX F(panLang.Call(Some(None,Some(strlit "EvmErr",(key,h))))f args).
Proof.
intros Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in E.
+destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exact(Safe(set_var key exn(set_locals(locals s)z))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E).
+injection E as Z _ _;subst tag;discriminate Tag.
Qed.
Definition Yf27:=match YbOf with|Dec _ _ _(panLang.Call(Some(_,Some(_,(_,h))))_ _)=>h|_=>panLang.Skip end.
Example create_handler_shape:YbOf=Dec(strlit "err")One(Const(n2w 0)) (panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yf27))))(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]).
Proof. reflexivity. Qed.
Example create_handler_safe:evm_error_free(evm_safe_callee 16)Yf27=true/\ evm_error_free(evm_safe_callee 16)Y1u=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf28 {F}:@YEX F YcH.
Proof.
destruct failed_prefix_shape as(Outer&Snap&Cond);rewrite Outer;apply YbOG.
- rewrite Snap;apply YbOF;rewrite Cond;apply YbOG.
+rewrite create_handler_shape;apply YbOF,Yf26.
exact(YBJ _(@Yn9 F 16)_(proj1 create_handler_safe)).
+exact(YBJ _(@Yn9 F 16)_(proj2 create_handler_safe)).
- exact(YBJ _(@Yn9 F 16)panLang.Skip eq_refl).
Qed.
End QPO.
Module QkB.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import Qcf Qhl ProtectedGlobal Qag.
Definition delete_family:=Ydz(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import Qap QcF QjU Qbv QaR QaT.
Lemma YyC {F}(s:state 64 F)bs tx hp msg fence first owns child floor a b:Y7 s bs tx msg fence first owns ->Yn s hp ->YfF s floor child a b ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->YfF s hp child a b.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Ptr C Ac St.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa&Pb&Wa&Wb&Ra&Rb&_);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold Yl in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yo a=Yo ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yo b=Yo ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Aeq:a=account)by(exact(Yba s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Yba s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
destruct C as(P1&P2&W1&W2&L1&L2&Apart).
refine(conj P1(conj P2(conj W1(conj W2(conj _(conj _ Apart)))))).
- split;[rewrite Aeq;exact(proj1(proj1 Group account Ia))|exact(proj2 L1)].
- split;[rewrite Beq;exact(proj1(proj1 Group storage Ib))|exact(proj2 L2)].
Qed.
End QkB.
Module Q66.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qap QaR Qbv.
Open Scope N_scope.
Definition Yf29 {F}(s:state 64 F)child:Prop:=exists bs tx msg fence first owns,Y7 s bs tx msg fence first owns/\load_table(memory s)child 168=load_table(memory s)msg 152/\load_table(memory s)child 176=load_table(memory s)msg 160.
End Q66.
Module Qb9J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qaa QZ Qgk QaH QJ Qaf Qa3 FrameIterationWork QaP Qab QaA QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaa FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import ProtectedGlobal.
Import Qae QQr QB3 Qbj QaA Qaa Qad Qr7 Qbe QJ.
Import lemmas.
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.
Import Qby Qeu.
Import Qdd QlD.
Definition Yf2A {F}(s en:state 64 F)(hp:word 64):=exists msg key,Ya s(strlit "msg")msg/\Ya en(strlit "addr")key/\ (w2n(msg+n2w 32)%w+8<=w2n hp ->Yl s msg 32=Word key).
Theorem Yf2B {F}(s t:state 64 F)hp n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")n ->w2n n<=65536 ->evaluate(YEq,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YEq s(Yh guestFn_set_code)en/\ Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame s en hp(Yac hp(n+n2w 8)%w) /\ FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\ evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return value),fin) /\ Qab.Yj t=Qab.Yj fin/\Yf2A s en hp/\ (forall addr,w2n Yy<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&AlAt&Al&At&Tail& ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(Yd8 st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Range:w2n hp+w2n n<=w2n Yy).
{ specialize(Grow Fit);rewrite Yq in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(YdO q _ _ _ _(YnG q eq_refl)Tail)as(u&Copy&Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(YdO q _ _ _ _(YnG q eq_refl)Next)as(v&SetCall&End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(Ydh c u None _ _ Copy)as(bd&lc&sc&rv&copied& (vs&A&L&_) &Eval&Frame&Names).
assert(CodeAt:code c=Yi)by exact(YN _ _(proj1 M)_ _ At).
assert(Dst:Ya c(strlit "stored_code")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "n")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as<-|discriminate A].
assert(Fc:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YYC st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_).
destruct(Ydh u v None _ _ SetCall)as(bd&env&sh&value&fin&Ent&Body&Last&_).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs&A&L&Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(YgT u _ _ Read)as(key& ->).
destruct(YKx u(strlit "msg")32 key Read)as(msg&Message&Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as<-.
assert(Fs:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YOW st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n Yy)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp(Yac hp(n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(Yqg _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj _(conj _(conj Body(conj Last(conj _ _)))))))))).
- eapply(Yd3e s u);[reflexivity|exact Heap].
- change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals u)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- exists msg,key;split;[|split;[reflexivity|]].
+unfold Ya in Message|-*;rewrite Names in Message;unfold c in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+intro Bound;unfold Yl in*;rewrite<-Cell;symmetry;apply OutsideCopy;auto.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
Theorem Yf2C {F}(s t:state 64 F)hp n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")n ->w2n n<=65536 ->evaluate(YEq,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YEq s(Yh guestFn_set_code)en/\ Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame s en hp(Yac hp(n+n2w 8)%w) /\ FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\ evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return value),fin) /\ Qab.Yj t=Qab.Yj fin/\Yf2A s en hp.
Proof.
intros M HP Max Narg Small Run.
destruct(Yf2B s t hp n ret M HP Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&E&Last&Addr&_).
exists en,fin,v;auto 12.
Qed.
End Qb9J.
Module QAq.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbm QZ QlN Qaa QcF Qbh QaR Qau Qat QaT Qae QdB QbE Qa0 Qfu QcU Qcp.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yf2D {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet/\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->low<=w2n bs+72 ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yav s ->Yav t.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Grow After Own BG TG Dom Byte Bound Prefix Write Links b u B U.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
rewrite BG,Bs in B;injection B as<-;rewrite TG,Ts in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r, (base=tx/\List.In spec tx_rows \/base=bs/\spec=YaL) ->Yl s base(record_offset spec)=Word(Yo r) ->YaT s hp r ->YaT t stop r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item((old++fresh)++warm) /\ Yl s base(record_offset spec)=Word(Yo item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybv s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item I)as(Ready&Apart).
assert(Eq:item=r)by(apply(Yba s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(YrR t hp stop r Grow);apply(Yfc s t hp r Tr Dom Byte).
intros x len a Seg[Low End];destruct Ready as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide x len Seg)as(Lo&_&Upper).
assert(Below:low<=w2n x).
{ destruct Prefix as[->|Guard];[lia|].
pose proof(Apart _ _ _ _ Guard Seg)as Away;unfold YU in Away.
change(w2n(n2w 88:word 64))with 88 in Away;lia. }
apply Write;[lia|lia|destruct Own as[O| ->];[|left;lia]].
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);[lia|lia|destruct After as[Late|Early];[left|right];lia]. }
split;[exact(Yic s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists stop,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yn in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists stop,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yl;rewrite Write;[exact Val| | |]];rewrite Yq by(pose proof(w2n_lt hp);lia);[lia|lia|left;lia].
+exact(conj(Row bs YaL q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
Theorem YN7 {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet/\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->low<=w2n bs ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yav s ->Yav t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Low.
exact(Yf2D s t bs tx msg fence first hp stop owns packet bytes low Group H T Grow Room Guard B G Dom Byte(N.le_trans _ _ _ Low(N.le_add_r _ _))).
Qed.
Theorem Yf2E {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n fence<=w2n packet ->(owns packet bytes \/packet=hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yav s ->Yav t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Keep.
exact(YN7 s t bs tx msg fence first hp stop owns packet bytes 0 Group H T Grow(or_introl Room)Guard B G Dom Byte(N.le_0_l _) (or_introl eq_refl) (fun a _=>Keep a)).
Qed.
Theorem Yf2F {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n msg+176<=w2n packet ->(owns packet bytes \/packet=hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yav s ->Yav t.
Proof.
intros Group H T Grow Room.
pose proof Group as(_&_&_&_&_&_&_&_&_&Low&_).
exact(Yf2E s t bs tx msg fence first hp stop owns packet bytes Group H T Grow ltac:(lia)).
Qed.
End QAq.
Module QFo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL QT QU Qb9I Qbo QQ QQr Qb9J QJ QAq QcG QkS QaR Qae Qby Qse Qcp Qad.
Open Scope N_scope.
Lemma YtH {F}(s t:state 64 F)bs tx msg fence first owns h top:Y7 s bs tx msg fence first owns ->table_heap_frame s t h top ->Yav s ->Yav t.
Proof.
intros Group[H T A S B G Dom Byte Keep].
pose proof Group as(h0&os&fs&ws&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as ->.
exact(Yf2F s t bs tx msg fence first h top owns h 0 Group H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)).
Qed.
Theorem Yf2G {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:let reg:=fun st=>YbK st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 -> (forall en fin hp ret,reached YEq s(Yh guestFn_set_code)en ->Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->w2n hp+w2n n<=w2n Yy ->Yn s hp ->Yf2A s en hp ->reg en ->evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->Yav en ->reg fin/\Yav fin/\forall a,watch a ->memory fin a=memory en a) ->evaluate(YEq,s)=(r,t) ->YaX r ->reg s ->Yav s ->reg t/\Yav t/\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init Links.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yf25 s t err(proj1 M)Run). }
2:{ exfalso;refine(YdNu _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Yf2C s t hp n ret M Ptr Max Narg Small Run)as(en&fin&v&At&Code&Len&Range&Heap&A&I&Exec&Last&Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr(YhJ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec(YtH s en bs tx msg fence first owns _ _(proj1 Init)Heap Links))as(Rt&L&W).
split;[exact(YgR fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
split;[exact(Ycc fin t Last L)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End QFo.
Module Qb9K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbm QZ QlN Qaa Qbi QcF QaJ QaR QN Qau Qat QaT Qae QdB QbE Qa0 Qfu QcU Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
  Definition Yf2H {F}(s t:state 64 F)bs tx(extra:word 64->N->Prop):=forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Ydn s hp extra(old++fresh) ->exists stop,Yn t stop/\w2n hp<=w2n stop/\ forall b len x,Yop extra(old++fresh)b len ->YD b len x ->memory t x=memory s x.
Theorem Yf2I {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop):Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yav s ->Y7 t bs tx msg fence first extra ->memaddrs t=memaddrs s ->be t=be s ->Yf2H s t bs tx extra ->Yav t.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)BlockOwn TxOwn Links(h2&o2&f2&w2&_&_&_&_&_&_&_&_&Bt&Tt&_)Dom Byte Frame.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:Ydn s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
destruct(Frame hp old fresh H Block Tx Group)as(stop&P&Span&Keep).
assert(W:forall b len x,extra b len ->YD b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }
assert(Next:forall r,List.In r(old++fresh) ->YaT s hp r ->exists q,Yo q=Yo r/\Yaw q=Yaw r/\YaT t stop q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
apply(YrR t hp stop r Span);apply(Yfc s t hp r Tr Dom Byte).
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj I Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(Yic s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(proj2 Tframe);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybv s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Yba s hp hp r q(proj1 Tr) (proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yl in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Yba s hp hp br q(proj1 Rb) (proj1(proj1 Group q InQ)));pose proof(proj2 Sb);pose proof(proj2 Sl)as WordQ;change(Yl s bs 72=Word(Yo q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yl in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb9K.
Module Qb9L.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaD QT QU QDW QQ Qb9K QTb Qm5 Qs2 Qkk QqV QaJ Qnc QaR QN Qau Qat QjR Qae Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).
Local Lemma Yf2J {F}(s:state 64 F)hp r c k:Ybl s hp r ->YV r c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(YSc s hp r c k Row Seg)as B.
destruct Row as(Base&_&Wide& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YV,YIi,Yr5 in Seg;unfold sourceBase in Base;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yde,Qat.table_stride in*;nia.
Qed.
Definition Yf2K {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(body:prog 64):=exists items r,Yv0 s bs pl rows n bo arr tx log builder msg fence first items/\ List.In r items/\Ya s(strlit "t")(Yo r) /\ (body=insert ->exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value).
Theorem Yf2L {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first body ret:let extra:=YS bs pl rows n bo arr tx log builder fence first in Y7 s bs tx msg fence first extra ->mapped s -> (body=insert \/body=del) ->Yf2K s bs pl rows n bo arr tx log builder msg fence first body ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yf2H s t bs tx extra.
Proof.
intros extra(h&os&fs&ws&Lay)M Kind(items&r&Ext&InR&T&Args)Run hp old fresh Hp Block Tx Rows.
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&_&Bo&To&_&Group&_&Range).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Ob:old=os).
{ apply(Yxk s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(Yxk s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(YE6 s bs pl rows n bo arr tx log builder msg fence first items r Ext InR hp old fresh ws Lay)as(Ready&Sep).
assert(Apart:Yau(Yop extra(old++fresh))r).
{ intros b len c k Own Seg;apply(Sep b len c k);[|exact Seg].
destruct Own as[O|(q&Q&I)];[now left|right;exists q;split;[apply in_or_app;now left|exact I]]. }
destruct Kind as[->| ->].
- destruct(Args eq_refl)as(key&value&K&V).
destruct(YIQ(w2n hp)s t _ M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Lim)))Run Logic.I)as(stop&P&Span&Max).
exists stop;split;[exact P|split;[exact Span|]].
intros b len x O C.
assert(Fit:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct O as[Own|(q&Q&Seg)];[exact(Range b len Own)|].
exact(Yf2J s hp q b len(proj1(proj1 Rows q Q))Seg). }
destruct Fit as(Low&Width&Bound).
exact(Ylk s t hp r key value ret Ready Hp Lim M T K V Run b len x Low Width Bound(proj1(YfV _ r)Apart b len O)C).
- exists hp;split.
+unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto) (proj1 M)Run);exact Hp.
+split;[lia|]. intros b len x O C;apply(Ywu s t r hp ret Ready(proj1 M)T Run).
intros(addr&size&Target&CellIn).
pose proof(Apart b len addr size O Target)as D.
unfold YU in D;unfold YD in*;lia.
Qed.
End Qb9L.
Module Qb9M.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO QES Qld Qmu QiL QT Qag QU QeB QEf QNo QuP QQ Qae7 Qxy QKw QYv Qb52 Qpl Qs2 QNP QajJ Qbh QaJ Qau Qat QsA Qae Qa9 QcU Qad.
Open Scope N_scope.
Import finite_map.
Import panLang.
  Definition Y13 hp r key:Prop:= (w2n Yy<=w2n key/\w2n key+Yaw r<=dimword 64) \/YLv hp r key.
Lemma Yf2M {F}phase(s:state 64 F)hp r key:YaT s hp r ->aligned 3 hp ->Ydam phase s hp r key ->Y13 hp r key.
Proof.
intros Row Al Key;right.
assert(Rel:Ydal hp r key ->YLv hp r key).
{ intro R;pose proof Row as((_&_&_&_&_&_&_&End&pos&_&_&_&Lay&_) &_).
exact(proj2(YdBd s(Yo r)hp _ _ _ pos _ key _ _ Lay End Al R)). }
destruct phase;[exact(Rel Key)|].
destruct Key as[R|(_&Res)];[exact(Rel R)|exact Res].
Qed.
Theorem read_result {F}(s t:state 64 F)hp r key value ret:YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Y13 hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order).
Proof.
intros R H A B[(Hi&Fit)|Res]M T K V Run.
- exact(YdEz s t hp r key(Word value)ret R H A B Hi Fit M T K V Run).
- exact(YeIx s t hp r key value ret R H A B Res M T K V Run).
Qed.
Theorem Yf2N {F}(s t:state 64 F)hp owns r rows key value ret:YaT s hp r ->Ydn s hp owns(r::rows) ->(forall q,List.In q rows ->Yo r<>Yo q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Y13 hp r key ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ (Yd7 r new=r \/w2n hp<=w2n(array_keys new)) /\YaT t stop(Yd7 r new) /\Ydn t stop owns(Yd7 r new::rows) /\ forall b n a,Yop owns rows b n ->YD b n a ->memory t a=memory s a.
Proof.
intros Row(Items&Pairs)Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_&Sep).
assert(Full:Yau(Yop owns rows)r).
{ intros b n c k[O|(q&In&S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Yop owns rows b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(q&In&Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B&W&Str&R) &_);exact(YcE _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base&Width&Wide&Rep) &Shape).
pose proof Rep as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,Yop owns rows b n ->YD b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L&Sz&End).
exact(Ylk s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End(proj1(YfV _ _)Full b n O)C). }
destruct(YqA s t hp ret M H Ah Hi Run)as(_&stop&P&Al&Span).
assert(Result:exists a, (Yd7 r a=r \/w2n hp<=w2n(array_keys a)) /\ YaT t stop(Yd7 r a) /\Yau(Yop owns rows)(Yd7 r a)).
{ destruct(read_result s t hp r key value ret Row H Ah Hi Q M T K V Run)as[Same|(ns&ord&top&Ptr&_&Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(Ysp _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YeXW t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a&Origin&Strong&Apart).
set(fresh:=Yd7 r a)in*.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+destruct(Items q(or_intror In))as((Bq&Wq&Sq&Rq) &Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Ymt s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+apply YCx;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
Local Abbreviation body:=(Yh guestFn_htab_set).
  Theorem Yf2O {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yo dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Y13 hp dst key ->(forall q,List.In q rows ->Yo dst<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcW s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaT s hp dst ->Ydn s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YvK segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=YxX segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (Yd7 dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YcW t top directory more records zones/\YpJ hp segments records zones more records zones/\ YaT t top(Yd7 dst arrays) /\Ydn t top owns(Yd7 dst arrays::rows) /\ (forall r,List.In r(Yd7 dst arrays::rows) ->YvK more records zones r) /\ (forall b len a,YeW s hp directory segments records zones b len ->YD b len a ->memory t a=memory s a) /\ (forall b len a,Yop owns rows b len ->YD b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=YeW s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:Ydn s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready&Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered&AwayRecords&Lists).
exact(YDN s hp directory segments records zones p bytes(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(Yon s hp directory segments records zones Dir b len Piece)]. }
destruct(Yf2N s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top&arrays&Ptr&A&Span&Origin&NewStrong&Final&Keep).
set(more:=YxX segments hp top).
assert(Shape:more=segments \/(more=YqW segments hp top/\w2n hp+24<=w2n top)).
{ unfold more,YxX;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YqC s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)Shape).
+exact(Yao _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> &_)];[exact R|left;exact R].
+split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+intros r[<-|In].
*exact(Yes7 s t hp top directory segments records zones dst(Yd7 dst arrays)Dir(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
*intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p&size&Range&L&H) &Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> &_)];[exact Range|left;exact Range]|auto]|exact Outside].
+split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
*exact(Keep b len a(or_introl(or_introl O))Cell).
*exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qb9M.
Module Qb9N.
Import Qb8q.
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
Import QaD QA1 Qb9M Qb8k Qbm Q0I Qb5 Qas Qmu QeX QoW Q78 Qdq QZ QT Qa4 QU Qb3 Qaa Qc2 QQ QnJ QBC Qbi QbO QcF Qb9B QqA QaJ QaR QN Qau Qat QhP Qyq QaT Qae Qa9 QdB QbE Qa0 QcU QcC.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque Yi evaluate.
  Definition Yf2P {F}(s:state 64 F)(dst key:word 64):=exists hp r,Yn s hp/\Yo r=dst/\YaT s hp r/\Y13 hp r key.
Lemma Yf2Q {F}(s:state 64 F)dst key hp r:Yf2P s dst key ->Yn s hp ->Yo r=dst ->Ybl s hp r ->YaT s hp r/\Y13 hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Yba s h hp q r(proj1 R)I);congruence).
unfold Yn in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Theorem Yf2R {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->Yf2P s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaU s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybl s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Tin Supported D ArgD Key Val Run.
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&target&post&Fresh& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(Yf2Q s dst key hp target Supported Ptr ltac:(congruence)Rt)as(Rq&J).
assert(Ne:forall q,List.In q(front++tail) ->Yo target<>Yo q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo front)(map Yo tail)(Yo target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YDc s hp owns _(target::front++tail) (fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Yf2N s t hp owns target(front++tail)key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Ready&Members&Keep).
pose proof(YDc t top owns _ _(fun r=>proj1(middle_members front tail(Yd7 target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yif s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YEl s t ret M Run)as Gl.
exists top,old,(pre++Yd7 target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YYc t tx _ pre target post arrays);rewrite<-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(old++(pre++Yd7 target arrays::post))++warm=front++Yd7 target arrays::tail)by(unfold front,tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
Theorem Yf2S {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf2P s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf2R s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yn in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len \/YV st b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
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
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaB t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo st))).
{ rewrite(YbU(Yag true)_(YbM _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows freshNew).
{ apply(YYc t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(Yif t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yif t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YU in*;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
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
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeDn s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YEl s t ret M Run(Yag false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
Theorem Yf2T {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word tab ->Yf2P s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Spec Mut Slot Target T K V Run.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(Yf2S s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns(fun b len O=>O)M Pair Spec Mut Target Slot T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(Ysb s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YD in*;lia].
*apply(Yic s t tx Fields).
intros q J;pose proof(Yf0H q J);unfold Yl;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YD;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf0l head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
End Qb9N.
Module Qb9O.
Import Qb9M.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QcH QT QU Qb3e QQ QBC QaJ Qau Qat QhP Qae Qa9 QcU Qad.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yf2U {F}(s t:state 64 F)hp owns pre dst post key value rv:mapped s ->Ya s(strlit "t")(Yo dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.NoDup(map Yo(pre++dst::post)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (Y13 hp dst key \/((forall x,YcI key(Yaw dst)x ->exists b len,Yop owns(pre++post)b len/\YD b len x) /\ w2n key+Yaw dst<=dimword 64)) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaT s hp dst ->Ydn s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (Yd7 dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YaT t top(Yd7 dst arrays) /\Ydn t top owns(pre++Yd7 dst arrays::post) /\ forall b len x,Yop owns(pre++post)b len ->YD b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yo dst<>Yo q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo pre)(map Yo post)(Yo dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YDc s hp owns _(dst::pre++post) (fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct Query as[Resident|(Query&Fit)]; [pose proof(Yf2N s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Resident H Al Max M T K V Run)as Step|pose proof(Yemw s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)as Step];destruct Step as(top&arrays&P&A&Span&Origin&New&Rows&Frame);exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame))))));exact(YDc t top owns _ _(fun r=>proj1(middle_members pre post(Yd7 dst arrays)r))Rows).
Qed.
End Qb9O.
Module Qb9P.
Import Qb9N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QcH Qbm QZ QlN QT QU Qaa QQ Qbi QcF QaJ QaR QN Qau Qat QaT Qae QdB QbE Qa0 Qfu QcU Qcp QhX Qb9O QZn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Yf2V {F}(s:state 64 F)tab key:Yf1P s tab key ->Yf2P s tab key.
Proof.
intros(h&r&H&A&R&Q);exists h,r;exact(conj H(conj A(conj R(or_intror Q)))).
Qed.
Theorem Yf2W {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop) (in_block:bool)row tab key value ret:Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yav s -> (in_block=true ->row=YaL) ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value -> (Yf2P s tab key \/ (w2n key+record_key_size row<=dimword 64/\ (forall a,YcI key(record_key_size row)a ->exists b len,extra b len/\YD b len a))) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yav t.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)BlockOwn TxOwn Links BlockOnly Member Slot M T K V KeyInput Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map Yo(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:Ydn s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[YaL]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaU s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yo item))by(congruence).
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaT s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Yba s hp hp item br Ready(proj1 Rb));pose proof(proj2 Sb);change(Yl s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Yba s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(Yf2U s t hp extra pre item post key value ret M Arg K V Unique Range ltac:(destruct KeyInput as[Res|(Fit&Query)]; [left;exact(proj2(Yf2Q s tab key hp item Res H ltac:(congruence) (proj1 Live))) |right;rewrite Size;split;[|exact Fit];intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]])H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,extra b len ->YD b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyX s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yys;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
assert(Next:forall r,List.In r(old++fresh) ->YaT s hp r ->exists q,Yo q=Yo r/\Yaw q=Yaw r/\YaT t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(Yd7 item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];apply(YrR t hp stop r ltac:(lia));apply(Yfc s t hp r Tr Dom Byte);intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as<-;rewrite Tt in Tg;injection Tg as<-.
split;[|split].
- apply(Yic s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(proj2 Tframe);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybv s tx _ _ spec Tx I)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Yba s hp hp r q(proj1 Tr) (proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z&A&_&Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yl in*;rewrite(proj2 Tframe);[exact Sr|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block Bin)as(xs&q&ys&Eq& (Sl&_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Yba s hp hp br q(proj1 Rb) (proj1(proj1 Group q InQ)));pose proof(proj2 Sb);pose proof(proj2 Sl)as WordQ;change(Yl s bs 72=Word(Yo q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z&A&Wz&Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D&WordS);split;[now rewrite Dom|].
unfold Yl in*;rewrite(proj2 Bframe);[exact WordS|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yf2X {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop) (in_block:bool)row tab key value ret:Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yav s -> (in_block=true ->row=YaL) ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,extra b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yav t.
Proof.
intros R B T W Eq InRow Cell M Tab K V Fit Query Run.
exact(Yf2W s t bs tx msg fence first extra in_block row tab key value ret R B T W Eq InRow Cell M Tab K V(or_intror(conj Fit Query))Run).
Qed.
End Qb9P.
Module Qb9Q.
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
Import QbZ QT Qa4 QU QDW Qve QeR QQ Qm5 QqV QaJ QN Qau QCK Qat QsA Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Theorem Yf2Y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r key ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yv0 s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key -> (evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) \/exists value,Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) ->Ycb s t bs tx msg fence first.
Proof.
intros M(hp&old&fresh&warm&Layen)Ext Ir T K Run0.
destruct(YE6 s bs pl rows n bo arr tx log builder msg fence first inners r Ext Ir hp old fresh warm Layen)as(Rs&Apart).
pose proof Layen as(Hen&Al&Lim&_).
destruct Run0 as[Run|(value&V&Run)].
- pose proof(Ywu s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:Yn t hp)by(unfold Yn in*;rewrite(QqV.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c&k&Seg&Cin).
destruct(YeXM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&_&_&_&Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YU,YD in*;lia. }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_del)ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al(conj(N.le_refl _)Lim)_ _ D B LK);apply Keys;cbn;tauto.
- destruct(YqA s t hp ret M Hen Al Lim Run)as(Names&top&Ht&Alt&Span).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(YJv s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(YeXM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b&len&Reg&Lb&Ln&Eb&Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YfV _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_set)ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto.
Qed.
End Qb9Q.
Module Qb9R.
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
Import QaD QfL Qb55 Qup Qb90 QZn Qas QZ QU QDW QzU Qx2 QnT QeR QQ Qb50 Qab Qb9H QFo Qb9K Qb9L Qb9P QPi QaR QN Qat Qae Qcp QT QDU Qks Qm5 QqV Qau Qa4 QjR QbZ Qb92 Qb9Q QaE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yf2Z {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:let builder:=BuilderKeyBuffer buf in mapped w ->Yav w ->YsC w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->evaluate(journal_body,dec_clock w)=(None,u) ->(Yav u/\Yk4 w u) /\ Ycb w u bs tx msg fence first/\YLa w u log.
Proof.
intros builder Mw Links LiveW Guard Nz B.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets& (h&os&fs&ws&Lay) &_&Ext&Cv).
destruct(Yapn w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeJr(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhU log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhU log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite FrEn;exact Mw).
pose proof Lay as(H&Al&Lim&_).
assert(Floor:YUH(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q&Iq& <-).
destruct(YE6 w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low&_) &_).
change(0+96<=w2n(Yo q));unfold sourceBase in Low;lia. }
pose proof(Yf22 w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)FrEn).
assert(Byte:be en=be w)by exact(f_equal(@be _ _)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Old:Y7 w bs tx msg fence first owns)by(exists h,os,fs,ws;exact Lay).
assert(R:Y7 en bs tx msg fence first owns).
{ exists h,os,fs,ws;exact(Ysg w en bs pl rows n bo arr tx log builder msg fence first h h os fs ws Lay P Al(conj(N.le_refl _)Lim)Bs Ts Dom Byte ltac:(intros;now rewrite Mem)). }
assert(ExtEn:Yv0 en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top&Alt&Max&_).
assert(Eq:top=h)by(unfold Yn in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm(Ysg en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm E H Al(conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G&Ne).
exact(conj(YesD w en _ _ _ Mem Dom Byte G)Ne). }
assert(Ln:Yav en).
{ refine(YtH w en bs tx msg fence first owns h h Old _ Links).
constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem]. }
assert(Bown:owns bs 80)by(left;left;left;auto).
assert(Town:owns tx 72)by(left;right;auto).
split.
2:{
assert(Update:evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists value,Ya en(strlit "value")value/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval]. }
destruct Target as(h0&rr&Hh&Addr&Row&Zone&Which).
assert(h0=h)by(unfold Yn in Hh,P;rewrite Hh in P;now injection P);subst h0.
split.
- refine(Yfr w en u _ _ _ _ _(Yf1K w en _ _ _ _ _ count FrEn) (Yfr en fin u _ _ _ _ _ _(Ya0 fin u _ _ _ _ _ FrU))).
destruct Which as[(off&Ioff&Slot)|(Reg&_)].
+destruct(YY2 off Ioff)as(spec&Tin&Mut&Eq);rewrite<-Eq in Slot.
destruct Update as[Del|(v&V&SetRun)].
*exact(Yf1U en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv Men R Tin Slot(ex_intro _ h(ex_intro _ rr(conj P(conj Addr Row))))T Del).
*exact(Yf1V en fin bs pl rows n bo arr tx log builder msg fence first spec tab key v rv Men R Tin Slot(ex_intro _ h(ex_intro _ rr(conj P(conj Addr(conj Row Zone)))))T K V SetRun).
+destruct(Cv tab Reg)as(r0&Ir&E).
exact(Yf2Y en fin bs pl rows n bo arr tx log builder msg fence first Lw r0 key rv Men R ExtEn Ir ltac:(now rewrite E)K Update).
- apply(YesH w fin u log FrU).
intros b len extra Lo Size Fit Gr.
assert(Regs:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
destruct Old as(h1&_&_&_&P1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in P1;rewrite H in P1;injection P1 as<-.
destruct(Bounds _ _ Regs)as(Lg&_&Bound).
exact(YesG w en fin log b len extra tab count h rr key rv Gr Lo Size(Fit h H)Lg Bound Count CapW Lt Tab FrEn Men P Addr Row Zone T K Update). }
split.
2:{
refine(YpL w fin u _(Ynq fin u FrU)).
apply(YpL w en fin).
- refine(YpL w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ynq _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p&Ptr0&Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Ptr0. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h0&rr&Hh&Addr&Row&_).
assert(h0=h)by(unfold Yn in Hh,P;rewrite Hh in P;now injection P);subst h0.
rewrite<-Addr in T.
split;[|split].
3:{ destruct Branch as[(At&Eval)|(At&Eval&Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p&Ptr0&Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact Ptr0.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YIQ low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At&Eval)|(At&Eval&Value)].
+intros a A;apply(Ywu en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c&len&Seg&C);pose proof(Yjz en h rr c len Row Seg);unfold YD in C;lia.
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0. }
exact(YOh en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_del)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+intros k I;exact(YbU k _(YbM k 10)(Yh guestFn_htab_set)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
apply(Ycc fin u FrU).
destruct Target as(h0&row&Hp&Addr&Row&Zone& [(off&Ioff&Slot)|(Reg&_)]).
- destruct(YY2 off Ioff)as(spec&Tin&Mut&Eq).
rewrite<-Eq in Slot.
destruct Branch as[(_&Ev)|(_&Ev&Value)].
+exact(Yf24 en fin bs tx msg fence first owns spec tab rv R Bown Town Ln Tin Slot Men T Ev).
+assert(V:Ya en(strlit "value")old)by(unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0).
exact(Yf2W en fin bs tx msg fence first owns false spec tab key old rv R Bown Town Ln ltac:(intro Bad;discriminate Bad)Tin Slot Men T K V(or_introl(Yf2V en tab key(Yf1R en tab key(ex_intro _ h0(ex_intro _ row(conj Hp(conj Addr(conj Row Zone))))))))Ev).
- destruct(Cv tab Reg)as(r&Ir&E).
assert(Arg:Ya en(strlit "t")(Yo r))by(now rewrite E).
destruct Branch as[(_&Ev)|(_&Ev&Value)].
+pose proof(YeXO en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv true ExtEn Ir R Men Arg K ltac:(intro Bad;discriminate Bad)Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&Bf&_).
apply(Yf2I en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(Yf2L en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men(or_intror eq_refl)_ Ev).
exists Lw,r;split;[exact ExtEn|split;[exact Ir|split;[exact Arg|intro Bad;discriminate Bad]]].
+assert(V:Ya en(strlit "value")old)by(unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0).
pose proof(YeXO en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv false ExtEn Ir R Men Arg K(fun _=>ex_intro _ old V)Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&Bf&_).
apply(Yf2I en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(Yf2L en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men(or_introl eq_refl)_ Ev).
exists Lw,r;exact(conj ExtEn(conj Ir(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
Qed.
End Qb9R.
Module Qb9S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qau Qae QZ QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaJ QcF.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnT QaE Qx2 Qb55 QzU QaR QbE Qb90.
Lemma Yf2a(P:word 64->Prop)(rows:list table_instance):exists selected,List.NoDup(map Yo selected) /\ (forall r,List.In r selected ->List.In r rows/\P(Yo r)) /\ (forall tab,P tab ->List.In tab(map Yo rows) ->List.In tab(map Yo selected)).
Proof.
induction rows as[|r rows(xs&ND&Sub&Cover)].
- exists[];split;[constructor|split;intros;contradiction].
- destruct(classic(P(Yo r) /\~List.In(Yo r)(map Yo xs)))as[(Yes&Fresh)|Skip].
+exists(r::xs);split;[constructor;assumption|split].
*intros q[<-|I];[split;[now left|exact Yes]|destruct(Sub q I);split;auto;now right].
*intros t Pt[E|I];[now left|right;exact(Cover t Pt I)].
+exists xs;split;[exact ND|split].
*intros q I;destruct(Sub q I);split;auto;now right.
*intros t Pt[<-|I];[apply NNPP;intro N;exact(Skip(conj Pt N))|exact(Cover t Pt I)].
Qed.
Definition YGC {F}(x:state 64 F)tx log b len:=forall count i hp r,FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n i<w2n count ->Yl x(YhU log i)0=Word(Yo r) ->Yn x hp ->Ybl x hp r -> ~(exists off,List.In off[16;32;48;64] /\Yl x tx off=Word(Yo r)) ->forall c k,YV r c k ->YU b len c k.
Import Qyg.
Theorem Yf2b {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior owns b len(extra:word 64->Prop):YsC x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Y7 x bs tx msg fence first owns ->owns b len ->YGC x tx log b len -> (forall t,extra t ->YgF prior t) -> (forall hp r,Yn x hp ->Ybl x hp r ->extra(Yo r) ->forall c k,YV r c k ->YU b len c k) ->YesB x log b len extra.
Proof.
intros(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv) (h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_)O Sep Regs Clear.
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&_&_&Bind&_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>extra tab \/exists i,w2n i<w2n count/\Yl x(YhU log i)0=Word tab).
destruct(Yf2a P allrows)as(items&ND&Sub&Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj ND _)))))).
- split.
+intros r I;destruct(Sub r I)as(J&Q).
destruct(proj1 Group r J)as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
*destruct Q as[X|(i&Lt&T)];[exact(Clear hp r H R X c k Seg)|].
destruct(classic(exists off,List.In off[16;32;48;64] /\Yl x tx off=Word(Yo r)))as[(off&Io&S)|No].
-- destruct(YY2 off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybv x tx _ _ spec Tx Tin)as(pre&q&post&E& ((_&Sl) &_)).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Aq).
assert(q=r)by(apply(Yba x h hp q r Rq R);congruence).
subst q;exact(Aq b len c k O Seg).
-- exact(Sep count i hp r N Lt T H R No c k Seg).
*apply(Apart log YP c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;apply Cover;[now left|apply in_map_iff].
destruct(Cv t(Regs t X))as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
intros i tab Lt T;apply Cover;[right;exists i;auto|].
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yl x tx off=Word tab ->exists r,Yo r=tab/\List.In r allrows).
{ intros off Io S;destruct(YY2 off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybv x tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sq) &_)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+apply(SlotMember 32);[cbn;auto|congruence].
+destruct(Cv tab Reg)as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.
Theorem Yf2c {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns b len:Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Y7 x bs tx msg fence first owns ->owns b len ->YGC x tx log b len ->YesC x log b len.
Proof.
intros(prior&R&_)Rt O Sep.
exact(Yf2b x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(fun _=>False)R Rt O Sep ltac:(intros;contradiction)ltac:(intros;contradiction)).
Qed.
Lemma Yf2d {F}(x:state 64 F)log b len extra hp r:YesB x log b len extra ->Yn x hp ->Ybl x hp r ->extra(Yo r) ->forall c k,YV r c k ->YU b len c k.
Proof.
intros(h&items&count&_&_&_&_&Gr&_&_&Cover)H R X.
apply Cover in X;apply in_map_iff in X as(q&Eq&I).
destruct(proj1 Gr q I)as(Rq&Aq).
assert(q=r)by(exact(Yba x h hp q r Rq R Eq));subst q.
intros c k S;exact(Aq b len c k(or_introl(conj eq_refl eq_refl))S).
Qed.
End Qb9S.
Module Qb9T.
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
Import QaD QfL Qas QT Qdv QUD QBm Qb51 QaE Qd0 QnT QQ Qb9R QN QaT Qcp Qup QbZ Qb55 Qab Qae QjJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YNj {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:let builder:=BuilderKeyBuffer buf in mapped en ->Yav en ->YbW bs tx log bo arr floor ->Ysf en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->witer journal_guard journal_body en last ->mapped last/\Yav last/\Yk4 en last/\ Ycb en last bs tx msg fence first/\YLa en last log.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W.
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M(conj Links(conj(Ynq _ _ eq_refl)(conj(Ya0 en en bs tx msg fence first eq_refl)(pass_frame en en log eq_refl))))).
- destruct IH as(Mw&Lw&Pw&Pass&Group).
pose proof(Yes5 en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfU journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(YI _ _ _ _ B Mw)|].
destruct(Yf2Z w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Lw Live Guard Nz B)as((Lu&Pu) &Move&Step).
refine(conj Lu(conj(YpL en w u Pw Pu)(conj(Yfr en w u bs tx msg fence first Pass Move)_))).
intros b len extra Lo Size Fit Gr.
destruct(Group b len extra Lo Size Fit Gr)as(Gw&Keep).
assert(FitW:forall p,Yn w p ->w2n b+len<=w2n p).
{ intros p P.
destruct Rt as(h0&_&_&_&Ptr&_&Lim&_).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj Ptr(conj(N.le_refl _)Lim))))as(hw&Hw&Lhw&_).
unfold Yn in P;rewrite P in Hw;injection Hw as<-.
specialize(Fit h0 Ptr);lia. }
destruct(Step b len extra Lo Size FitW Gw)as(Gu&Keep').
split;[exact Gu|intros a A;exact(eq_trans(Keep' a A)(Keep a A))].
Qed.
Theorem Yf2e {F}(en z:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor rv:let builder:=BuilderKeyBuffer buf in mapped en ->Yav en ->YbW bs tx log bo arr floor ->Ysf en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->evaluate(Yh guestFn_state_restore,en)=(Some(panSem.Return rv),z) ->Yav z/\Yk4 en z.
Proof.
intros builder M Links Bounds Live Run.
destruct(Y6t en z _ Run)as(last&W&_& ->).
destruct(YNj en last bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live W)as(_&L&P&_).
exact(conj(Ycc last(empty_locals last)eq_refl L) (YpL en last _ P(Ynq _ _ eq_refl))).
Qed.
End Qb9T.
Module Qb9U.
Import QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import QaD Qb55 Qb9S Qup Qb2 QBm QzU Qaa Qap QcF Qbv Qau Qae Qad.
Open Scope N_scope.
Import alignment.
Lemma Yf2f {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:YsC x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YS bs pl rows n bo arr tx log builder fence first b len ->YGC x tx log b len.
Proof.
intros(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Ob cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&A).
destruct(Ext hp old fresh warm Lay)as(Group&_).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(Rq&Aq).
assert(q=r)by exact(Yba x hp h q r Rq R A).
subst q;exact(Aq b len c k Ob Seg).
Qed.
Lemma Yf2g {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first:Ysf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->YLa x y log ->forall off,off+8<=176 ->Yl y msg off=Yl x msg off.
Proof.
intros Live Pass.
destruct(Yerz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior&L).
pose proof L as(_&_&_&_&_&_&Rt&_).
set(len:=w2n first-w2n fence).
assert(O:YS bs pl rows n bo arr tx log builder fence first fence len)by(right;split;reflexivity).
pose proof(Yf2f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L O)as Sep.
pose proof(Yf2b x bs pl rows n bo arr tx log address builder msg fence first prior(YS bs pl rows n bo arr tx log builder fence first)fence len(fun _=>False)L Rt O Sep(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h&old&fresh&warm&Ptr&_&_&_&_&Lo&MsgEnd&First&_&_&_&_&_&_&_&Bounds).
destruct(Bounds _ _ O)as(B&Size&Fit).
assert(U:forall hp,Yn x hp ->w2n fence+len<=w2n hp).
{ intros hp P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-;exact Fit. }
destruct(Pass fence len _ B Size U G)as(_&Keep).
intros off Small;unfold Yl;apply Keep;unfold YD,len;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma Yf2h {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first child:Ysf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->Yk4 x y ->YLa x y log ->YH child ->Ybi x child msg ->Ybi y child msg.
Proof.
intros Live(High&_)Pass(Scratch&End&_) (Ac&St).
change(w2n child+280<=2965299200)in End.
assert(C:forall off,off<=176 ->load_table(memory y)child off=load_table(memory x)child off).
{ intros off Small;unfold load_table;f_equal;apply High;change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->load_table(memory y)msg off=load_table(memory x)msg off).
{ intros off Small;unfold load_table;f_equal.
exact(Yf2g x y bs pl rows n bo arr tx log address builder msg fence first Live Pass off Small). }
unfold Ybi;rewrite !C,!M by lia;auto.
Qed.
End Qb9U.
Module Qb9V.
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
Import QaD QDW QQy Qve QPU Qwr Qbh QaJ QaR QN Qau Qat Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Lemma Yf2i {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Y7 s bs tx msg fence first(YIv(YS bs pl rows n bo arr tx log builder fence first)L).
Proof.
intros(hp&old&fresh&warm&Lay)Ext.
destruct(Ext hp old fresh warm Lay)as(G&Ne).
destruct Lay as(H&A&Hi&B&T&Fm&M&End&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Hi(conj B(conj T(conj Fm(conj M(conj End(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;split;[exact(proj1(proj1 Gr r I))|].
intros b len c k[Own|(q&Q&Seg)]Sr;[exact(proj2(proj1 Gr r I)_ _ _ _ Own Sr)|].
exact(proj2 G r q(in_or_app _ _ _(or_intror I))(in_or_app _ _ _(or_introl Q)) (fun E=>Ne q r Q I(eq_sym E))_ _ _ _ Seg Sr).
- intros b len[Own|(r&I&Seg)];[exact(Bounds b len Own)|].
destruct(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))as(Base&_&Str&Rep).
exact(YcE s hp _ _ _ _ Rep Base Str b len Seg).
Qed.
  Lemma Yf2j {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall r b len a,List.In r L ->YV r b len ->YD b len a ->memory t a=memory s a) ->Y7 t bs tx msg fence first(YIv(YS bs pl rows n bo arr tx log builder fence first)L) ->Yv0 t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(h&prev&fresh0&warm0&Init)Ext H Pt Grow Dom Byte Keep(hq&o2&f2&w2&Hq&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_)ht old fresh warm Lay.
pose proof(Ydo s hp h H(proj1 Init))as Eq;subst h.
pose proof(Ydo t stop hq Pt Hq)as Eq;subst hq.
pose proof(Ydo t stop ht Pt(proj1 Lay))as Eq;subst ht.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&Gr&_).
assert(RdL:forall x,List.In x((old++fresh)++warm) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gr x I))).
assert(RdO:forall x,List.In x((o2++f2)++w2) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:old=o2)by(apply(Yz4 t bs _ stop stop old o2 Bl Bo);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:fresh=f2)by(apply(Yz4 t tx _ stop stop fresh f2 Tl To);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:warm=w2)by(apply(Yz4 t msg _ stop stop warm w2 Wl Wo);intros x I;[apply RdL|apply RdO];apply in_or_app;right;exact I).
subst o2 f2 w2.
pose proof(proj1(Ext hp prev fresh0 warm0 Init))as G0.
pose proof(YxY s hp _ _ L(fun x I=>in_or_app _ _ _(or_introl I))G0)as Sub.
pose proof(YlZ s t hp stop _ L Sub Grow Dom Byte Keep)as G.
assert(Cross:forall r q,List.In r L ->List.In q((old++fresh)++warm) ->Yau(YV r)q).
{ intros r q I J b len c k Sr Sq.
apply(proj2(proj1 Gr2 q J)b len c k);[right;exists r;auto|exact Sq]. }
split.
- split.
+intros r I;apply in_app_or in I as[I|I];[exact(proj1 G r I)|exact(proj1 Gr r I)].
+intros r q I J Ne;apply in_app_or in I as[I|I];apply in_app_or in J as[J|J].
*exact(proj2 G r q I J Ne).
*intros b len c k Sq Sr;pose proof(Cross r q I J c k b len Sr Sq);unfold YU in*;lia.
*exact(Cross q r J I).
*exact(proj2 Gr r q I J Ne).
- intros r q I J E.
pose proof(Cross r q I J(Yo r)88(Yo q)88(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold YU in Dis;rewrite E in Dis;lia.
Qed.
End Qb9V.
Module Qia.
  Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QJ Qab QU QaP Qa3 FrameIterationWork QaX Qge QZ Qap Qas QaG Qcs QjO QfH QkX Qb2 QjI Qcp Qdv QBm QaH Qbp.
Open Scope N_scope.
  Definition Y74 {F}(s:state 64 F)child:=exists bs pl rows n bo arr tx log buf address msg fence first floor,Yav s/\YbW bs tx log bo arr floor/\ Ysf s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first/\ YH child/\Ybi s child msg.
  Definition Yf2k {F}(s:state 64 F)child:=~Y0V s \/Yl s child 160<>panSem.Word(n2w 0).
  Definition Yf2l {F}(ready mid:state 64 F)(rec child:word 64):Prop:=YBh mid child/\ (forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory ready a) /\ spendable mid child<=spendable ready child.
Definition Yf2m {F}(start:state 64 F)(cut:N):Prop:=forall fin ready mid child rec,reached QG.entry_call start Qcs.finish_body fin ->YF fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->reached Qcs.finish_body fin YcH ready ->Yj ready=Yj fin ->Ya ready(strlit "child")child ->Ya ready(strlit "kind")(n2w 2) ->Yl ready child 160=panSem.Word(n2w 0) ->YBh ready child ->evaluate(YcH,ready)=(None,mid) ->cut<=clock mid ->Yf2l ready mid rec child.
  Definition Yf7 {F}(start:state 64 F)(cut:N):Prop:= (forall head pre child,reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->cut+1<=clock pre ->YF(dec_clock pre)child ->YBh(dec_clock pre)child) /\ (forall head pre site fin child,reached QG.entry_call start driver head ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->cut+1<=clock pre ->follows_route YwE YR(dec_clock pre)YmH site ->Yj fin=Yj site ->reached QG.entry_call start Qcs.finish_body fin ->YF(dec_clock pre)child ->Yf2k(dec_clock pre)child ->Y74(dec_clock pre)child) /\ Yf2m start cut.
End Qia.
Module QsN.
Import Lia.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QN QT QJ Qx2 Qyg Qat.
Import alignment.
Import QQ Qad QaQ Qac Qa9 Qae Qks Qab Qbi Qbh QBA QaE QnT.
Import QPn QaZ ProtectedGlobal.
Import Qd0 QPi.
Import QNi QayJ QayH QM5 QGH QKe Qbv Qap QHX QjU QGb QaR Qbb Qay8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qmp Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qbi Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR Qbb QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QnC.
Import QN QQ SiteTracker QJ Qx2 QiN QaE Qad Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import Qwr Qqf QD2 Qb2 Qbv Qap QpM QME QN QaE QjU Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker Qd0 QPn Qks Qac QBA.
Import Qab Qat QaD Qbh QaR QQ Qbi.
Import QPi QNi QiN QTA QaQ QaT Qve QjJ QCJ QRY QnT QUx QBm QM5 QKe QHX QGH Qyg Qx2.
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
Import QaD QfL Qas QT Qdv QBm QaE Qd0 QnT QQ QN QaT Qcp Qup Qab Qae QjJ QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import QaD Qup Qb2 QBm Qap Qbv Qae Qad.
Import alignment.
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
Import QaD Qve Qwr Qbh QaR QN Qat Qae.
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
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import QZ Qac QhI QbY Qab Qbi Qat QfS QaE Qa9.
Import alignment.
Import QaD.
Import Qbh Qhl ProtectedGlobal.
Import Qap QjU Qbv QaR QBA QHX Qyg QaT QKe QGH QM5 QNi QnT QaE Qay8 Q7U Qb9T Qb9U Qb9V QkB QfL Qb2 QjI Qia.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yf2n {F}(u v:state 64 F)tx floor log buf address prior count(initial:word 64)child warm_floor a b:mapped u ->w2n tx+72<=w2n address ->w2n initial<=YbQ ->Yn u warm_floor ->YH child ->FLOOKUP(globals u)journal_key=Some(ValWord count) ->0<w2n count<=w2n initial ->YRD u tx floor log buf address prior(w2n count) ->Yuc u log(w2n initial)(Yx1 u tx address prior) ->YfF u warm_floor child a b -> (forall en hp outer rows,Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)u) ->YnR u tx hp log buf outer rows ->Yo outer=address -> (forall ptr,YgF rows ptr<->YgF prior ptr) ->exists bs msg fence first owns,Y7 en bs tx msg fence first owns/\ (forall r,List.In r rows ->forall c n,YV r c n ->owns c n) /\ load_table(memory en)child 168=load_table(memory en)msg 152/\load_table(memory en)child 176=load_table(memory en)msg 160) ->evaluate(journal_body,u)=(None,v) ->YfF v warm_floor child a b/\(forall x,w2n Yy<=w2n x ->memory v x=memory u x).
Proof.
intros Mu Ord Cap Floor Fr Count Range(hp&outer&rows&Registry&Grow&Id&Dir&Ptr&Keys&Inner)Hist Warm Sites Run.
pose proof Dir as(_&_&_&_&H&Fit&J&_& (R&L&_) &_).
assert(At0:warm_floor=hp)by(unfold Yn in Floor,H;rewrite H in Floor;injection Floor;auto).
assert(FloorLe:w2n warm_floor<=w2n hp)by(rewrite At0;lia).
pose proof(Yjz u hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(TxEnd:w2n tx+72<=w2n hp)by(rewrite<-Id in Ord;lia).
destruct(YeJr u v log count(proj1 Mu)J Count(proj1 Range)Run)as(en&fin&out&T&K&Before&After&Branch).
pose proof(YeK2 u u log(w2n count)(w2n initial)_ Hist ltac:(lia)Cap ltac:(pose proof(w2n_lt hp);lia) (fun x _=>eq_refl))as Current.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Current _ Lt)as(tab&key&val&Tab0&Key0&Val0&Allowed).
rewrite Tab0 in T;rewrite Key0 in K.
pose proof(YeJm u en tx hp log buf outer rows _ Dir TxEnd Before)as Den.
assert(Entry:YeK7 u en tx log).
{ intros x Cell;exact(f_equal(fun z:state 64 F=>memory z x)Before). }
assert(We:YfF en warm_floor child a b)by exact(YdDW u en warm_floor child a b(f_equal(@memory _ _)Before)(f_equal(@memaddrs _ _)Before)(f_equal(@be _ _)Before)Warm).
assert(Lift:(YfF fin warm_floor child a b/\ (forall x,w2n Yy<=w2n x ->memory fin x=memory en x)) ->YfF v warm_floor child a b/\(forall x,w2n Yy<=w2n x ->memory v x=memory u x)).
{ intros(Rows&High);split.
- exact(YdDW fin v warm_floor child a b(f_equal(@memory _ _)After)(f_equal(@memaddrs _ _)After)(f_equal(@be _ _)After)Rows).
- intros x Above;exact(eq_trans(f_equal(fun z:state 64 F=>memory z x)After)(eq_trans(High x Above)(f_equal(fun z:state 64 F=>memory z x)Before))). }
apply Lift.
destruct Branch as[(At&Del)|(At&SetRun&V)].
all:assert(Known:Yx1 en tx(Yo outer)rows tab key); [destruct Allowed as[(off&Ix&Slot)|[Eq|Reg]]; [left;exists off;split;[exact Ix|];refine(YeKn u en tx log off tab _ _ _ Entry Slot); [pose proof(w2n_lt address);lia|destruct Ix as[<-|[<-|[<-|[]]]];lia|exact(Qbb.YbH _ _ _ _ At)] |right;left;congruence|right;right;exact(proj2(Registry tab)Reg)]|].
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs&msg&fence&first&owns&Group&Cov&Ac&St).
destruct(YeL8 en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r&Eq&Ready&Aa&Ab).
apply(YeL5 en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab(proj1(proj2(proj2(proj2(proj2 Den)))))Fit(path_mapped _ _ _ _ Mu At)ltac:(rewrite Eq;exact T)).
right;exact Del.
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs&msg&fence&first&owns&Group&Cov&Ac&St).
destruct(YeL8 en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r&Eq&Ready&Aa&Ab).
apply(YeL5 en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab(proj1(proj2(proj2(proj2(proj2 Den)))))Fit(path_mapped _ _ _ _ Mu At)ltac:(rewrite Eq;exact T)).
left;exists key,val;rewrite Val0 in V;auto.
Qed.
Lemma Yf2o {F}(x y:state 64 F)bs tx msg fence first owns i:Yj y=Yj(set_global journal_key(ValWord i)x) ->Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns.
Proof.
intros Fr(hp&old&fresh&warm&H&A&Hi&B&T&Fm&M&End&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)Fr).
assert(Gl:forall k,k<>journal_key ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Ne;rewrite(f_equal(@globals 64 F)Fr:globals y=globals(set_global journal_key(ValWord i)x)).
cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;match goal with|-context[if ?c then _ else _]=>destruct c as[E|E]end;[congruence|reflexivity]. }
assert(Rows:forall base specs items,List.Forall2(YaU x base)specs items ->List.Forall2(YaU y base)specs items).
{ intros base specs items All;induction All as[|spec r specs items((Ma&Ce) &W)All IH];constructor;[|exact IH].
split;[split;[rewrite Dom;exact Ma|unfold Yl in*;rewrite Mem;exact Ce]|exact W]. }
exists hp,old,fresh,warm.
unfold Yn in*.
split;[rewrite Gl by discriminate;exact H|].
split;[exact A|split;[exact Hi|split;[exact B|split;[exact T|split;[exact Fm|split;[exact M|split;[exact End|]]]]]]].
split;[rewrite Gl by discriminate;exact Bs|split;[rewrite Gl by discriminate;exact Ts|]].
split;[exact(Rows _ _ _ Bl)|split;[exact(Rows _ _ _ Tl)|split;[exact(Rows _ _ _ Wl)|split;[|exact(conj ND Bounds)]]]].
refine(YlZ x y hp hp _ _ Gr(N.le_refl _)Dom Byt _).
intros r b len a _ _ _;now rewrite Mem.
Qed.
  Theorem Yf2p {F}(e last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor child:let builder:=BuilderKeyBuffer buf in mapped e ->Yav e ->YbW bs tx log bo arr floor ->Ysf e bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->YH child ->Ybi e child msg ->YBh e child ->witer QnT.journal_guard journal_body e last ->YBh last child/\(forall x,w2n Yy<=w2n x ->memory last x=memory e x) /\ mapped last/\Yav last/\Ybi last child msg/\ Ysf last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links Bounds Live Fc Ml(h0&a&b&Room&Seed)W.
pose proof Live as(rn&prior&L&Rn&Cap&Dir&Hist&Rt&Own&Ext&Cv).
assert(Low:88<=w2n log/\88<=w2n tx/\w2n tx+72<=w2n address/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ YS bs pl rows n bo arr tx log builder fence first log YP).
{ destruct Bounds as(Before&After&Bo&Arr&_).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof Rt as(h2&os2&fs2&ws2&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bd).
pose proof(proj1(Bd _ _ Regs))as Lo.
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Rt as(h1&os1&fs1&ws1&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot]. }
repeat split;try assumption;lia. }
destruct Low as(LogLow&TxLow&Ord&Before&After&Regs).
assert(Heads:forall w,witer QnT.journal_guard journal_body e w ->mapped w/\Yav w/\(forall x,w2n Yy<=w2n x ->memory w x=memory e x) /\Ybi w child msg/\ Ysf w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ intros w Wi.
destruct(YNj e w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live Wi)as(Mw&Lw&Pw&_&Gw).
refine(conj Mw(conj Lw(conj(proj1 Pw)(conj(Yf2h e w bs pl rows n bo arr tx log address builder msg fence first child Live Pw Gw Fc Ml)_)))).
exact(Yec4 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M TxLow Ord LogLow Cap Rn Dir Hist Regs Before After Rt Own Ext Cv Wi). }
assert(Rebase:forall w h,witer QnT.journal_guard journal_body e w ->YfF w h child a b ->exists top,Yn w top/\YfF w top child a b).
{ intros w h Wi R;destruct(Heads w Wi)as(_&_&_& (Ac&St) & (_&_&Lw&_&_&_&_&Rw&_&Ew&_)).
pose proof(Yf2i w bs pl rows n bo arr tx log builder msg fence first Lw Rw Ew)as G.
pose proof G as(top&_&_&_&Ht&_);exists top;split;[exact Ht|].
exact(YyC w bs tx top msg fence first _ child h a b G Ht R Ac St). }
assert(Rows:forall w,witer QnT.journal_guard journal_body e w ->exists h,YfF w h child a b).
{ intros w Wi;induction Wi as[|w wv r u Wi IH G Nz Tick Step Flow];[exists h0;exact Seed|].
destruct IH as(h&R);destruct(Rebase w h Wi R)as(top&Ht&Rt0).
destruct(Heads w Wi)as(Mw&_&_&Lk&Lv).
assert(r=None)by(destruct Flow as[->| ->];[reflexivity|pose proof(YfU journal_body eq_refl _ _ _ Step)as X;contradiction]);subst r.
destruct(Y8G w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Lv)as(count&pr&Lw&Cw&Capw&Dw&Hw&Rw&_&Ew&Cvw).
destruct(Yapn w wv G Nz)as(snap&value&_&Found&Pos).
assert(value=count)by(change(FLOOKUP(globals(dec_clock w))journal_key=Some(ValWord value))in Found;rewrite Cw in Found;injection Found;auto);subst value.
exists top;refine(proj1(Yf2n(dec_clock w)u tx first log(n2w 0)address pr count count child top a b Mw Ord Capw Ht Fc Cw _ Dw Hw(YdDW w(dec_clock w)top child a b eq_refl eq_refl eq_refl Rt0)_ Step)).
- lia.
- intros en hp outer rws Fr Dn Id Reg.
pose proof(YeYM(dec_clock w)bs pl rows n bo arr tx log builder msg fence first(n2w 0)address pr Lw Ew Cvw)as Dx.
pose proof Dn as(_&_&_&_&Hn&_&_&_& (_&_&Rk&_) &_).
pose proof(Yf2i(dec_clock w)bs pl rows n bo arr tx log builder msg fence first _ Rw(Dx hp outer rws Hn Id Reg Dn))as G2.
exists bs,msg,fence,first,(YIv(YS bs pl rows n bo arr tx log builder fence first)(List.filter(fun r=>bool_decide(Yaw r=32))rws)).
split;[exact(Yf2o(dec_clock w)en bs tx msg fence first _ _ Fr G2)|split].
+intros r I c k Seg;right;exists r;split;[|exact Seg].
apply filter_In;split;[exact I|apply bool_decide_spec;exact(proj1(proj1(proj2(Rk r I))))].
+assert(Me:memory en=memory w)by exact(f_equal(@memory 64 F)Fr);rewrite Me;exact Lk. }
destruct(Rows last W)as(h&R);destruct(Heads last W)as(Ml' &Ll&High&Lk&Lv).
split;[exists h,a,b;split;[exact Room|exact R]|exact(conj High(conj Ml'(conj Ll(conj Lk Lv))))].
Qed.
Lemma Yf2q {F}(x y:state 64 F)child:Yj y=Yj x ->Y74 x child ->Y74 y child.
Proof.
intros E(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&Fc&Ml).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj(Ycc x y E Links)(conj Bounds(conj(Y8G x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live) (conj Fc(YoC x y child msg(f_equal(@memory 64 F)E)Ml))))).
Qed.
Theorem Yf2r {F}(e last:state 64 F)child:mapped e ->Y74 e child ->YBh e child ->witer QnT.journal_guard journal_body e last ->YBh last child/\(forall x,w2n Yy<=w2n x ->memory last x=memory e x) /\Y74 last child.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&buf&address&msg&fence&first&floor&Links&Bounds&Live&Fc&Ml)Seed W.
destruct(Yf2p e last bs pl rows n bo arr tx log buf address msg fence first floor child M Links Bounds Live Fc Ml Seed W)as(R&High&_&Ll&Lk&Lv).
split;[exact R|split;[exact High|]].
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj Ll(conj Bounds(conj Lv(conj Fc Lk)))).
Qed.
End QsN.
Module Qb9W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT QN QaA Qak QcL Qgk.
Open Scope N_scope.
Import Parameters.
Import QG QzZ.
Import lemmas.
Local Opaque evaluate Yi.
Import Qdz Qdi Qaq QcK.
Lemma Yf2s {F}(s t:state 64 F)(P:state 64 F->Prop)lower:code s=Yi -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall q args x body ls rt v z,reached Qdz.epilogue_call s q x ->YJ q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->lower<=clock z ->P call ->P z) ->evaluate(Qdz.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Hit:reached Qdz.epilogue_call s(Yh guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)].
exists vs;exact(conj Args(conj L(YkD _ _ _ _ Run))). }
cbv[Yh guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdO _ _ _ _ _(fun x y v H=>YiM p eq_refl x y _ H)Body)as(mid&Choose&End);pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:Yj(set_locals(locals s)z)=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _(If ?g ?a ?b)_=>destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(YbP _ _ _ _ _ Choose Logic.I)as(vs2&p&locals2&shape2&value&out&Args2&Lookup&E&_& ->).
apply(Move out(set_locals(locals en)out)eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site(conj eq_refl eq_refl)_ E _(Move en(set_locals locals2(dec_clock en))eq_refl Pen)).
+exists vs2;exact(conj Args2(conj Lookup(YkD _ _ _ _ Choose))).
+pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as<-;exact Pen.
Qed.
End Qb9W.
Module Qb9X.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qad QZ QN Qx2 Qyg Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QcU Qae QN8 Qau QBA QLU QGH.
  Lemma storage_only {F}(s:state 64 F)tx hp log buf outer rows:let xs:=List.filter(fun r=>bool_decide(Yaw r=32))rows in YnR s tx hp log buf outer rows ->YnR s tx hp log buf outer xs/\ (forall ptr,YgF xs ptr<->YgF rows ptr).
Proof.
intros xs(Ts&Slot&Base&Al&H&Max&J&Cap& (Ro&Lo&Items&Ne) &ns&next&N1&N2&Own).
assert(Sub:forall r,List.In r xs ->List.In r rows)by(intros r I;exact(proj1(proj1(filter_In _ _ _)I))).
assert(Eq:forall ptr,YgF xs ptr<->YgF rows ptr).
{ intro ptr;split;intros(r&I&E&Size);exists r;split;auto.
apply filter_In;split;[exact I|apply bool_decide_spec;exact Size]. }
split;[|exact Eq].
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj Cap _)))))))).
split.
- split;[exact Ro|split;[exact Lo|split]].
+intros r I;exact(Items r(Sub r I)).
+intros r q I K;exact(Ne r q(Sub r I)(Sub q K)).
- exists ns,next;split;[exact N1|split;[exact N2|]].
intros i v A B C;exact(proj2(Eq v)(Own i v A B C)).
Qed.
Theorem Yf2t {F}(s t:state 64 F)tx floor log buf address prior count hp stop:YRD s tx floor log buf address prior count ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YD tx 72 a ->memory t a=memory s a) -> (forall i off,w2n i<count ->off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off) -> (forall r,YaT s hp r -> (Yl s tx 32=Word(Yo r) \/YgF prior(Yo r)) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->YRD t tx floor log buf address prior count.
Proof.
intros(h&outer&rows&Reg&Grow&Id&Dir&Ptr&Keys&Inner)H Pt At Span Tx Dom Byte Names TxK Jc Rows.
pose proof Dir as(_& (_&Slot) &_&Al&P&Lim&_&_& (R&_&Items&_) &_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(storage_only s tx hp log buf outer rows Dir)as(D&Eq).
set(xs:=List.filter(fun r=>bool_decide(Yaw r=32))rows)in*.
assert(Key:forall r,Ymi s log count hp r ->Ymi t log count stop r).
{ intros r;apply(YOf s t log count count hp stop r r(N.le_refl _)eq_refl).
- intros i o Lt[->| ->];apply Jc;lia.
- intros k(endp&A&B&C&Dk&E);exists endp;refine(conj A(conj B(conj C(conj _ E))));lia. }
exists stop,outer,xs;split;[intro p;rewrite Eq;apply Reg|split;[lia|split;[exact Id|split;[|split]]]].
- refine(YeJb s t tx hp stop log buf outer xs D Tx Pt At Span Names Dom Byte _).
intros b len a[(-> & ->)|[Seg|(r&I&Seg)]]A.
+exact(TxK a A).
+exact(Rows outer R(or_introl Slot)b len a Seg A).
+apply filter_In in I as(I&Size);apply bool_decide_spec in Size.
refine(Rows r(proj1(Items r I))_ b len a Seg A).
right;apply(proj1(Reg _));exists r;auto.
- intros i Lt S Nonzero;rewrite(Jc i 0 Lt ltac:(lia))in S;rewrite(Jc i 16 Lt ltac:(lia))in Nonzero.
destruct(Ptr i Lt S Nonzero)as(p&P&RegP);exists p;split;[now rewrite(Jc i 24 Lt ltac:(lia))|exact(proj2(Eq p)RegP)].
- split;[exact(Key outer Keys)|intros r I].
apply filter_In in I as(I&_);destruct(Inner r I)as(L&K);exact(conj L(Key r K)).
Qed.
End Qb9X.
Module Qvo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qau QZ QT.
Open Scope N_scope.
Import QQq.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QcF.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnT QaE Qx2 QzU QbE Qb90 Qb9X QRw QDW QeR QcU Qaa Qb50 Qyg QGH QKe QHX QaJ.
Definition YbN {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:=exists prior,(exists rn,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbQ/\ YRD x tx floor log kbuf address prior(w2n rn) /\ Yuc x log(w2n rn)(Yx1 x tx address prior) /\ Yak x bs pl rows n bo arr tx log builder msg fence first/\YvC x tx log/\ Yv0 x bs pl rows n bo arr tx log builder msg fence first L/\ (forall p,YgF prior p ->exists q,List.In q L/\Yo q=p)) /\YUH lo prior.
  Theorem Yf2u {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YD tx 72 a ->memory t a=memory s a) -> (forall a,YD log YP a ->memory t a=memory s a) -> (Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Yv0 t bs pl rows n bo arr tx log builder msg fence first L/\ forall r,List.In r(L++fresh) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior& (rn&N&Cap&Dir&Hist&_&OH&Ext&Cv) &Floor)Lay New Grow After Dom Byte Keys TxK Keep Frame.
pose proof Lay as(H&_&_&_&TX&FM&MF&FH&_&_&_&Tx&_&Gr&_).
pose proof New as(Pt&At&Max&_).
pose proof(w2n_lt hp)as Top.
destruct(Frame Ext)as(Et&Row).
assert(Txc:forall i,i+8<=72 ->Yl t tx i=Yl s tx i).
{ intros i I;unfold Yl;apply TxK;unfold YD;rewrite Yq by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off).
{ intros i off Lt O;destruct(YzS log i ltac:(lia)ltac:(lia))as(P&Q).
unfold Yl;apply Keep.
unfold YD;rewrite Yq by lia;lia. }
assert(Member:forall off r,List.In off[16;32;48;64] ->Yl s tx off=Word(Yo r) ->YaT s hp r ->List.In r fresh).
{ intros off r I Slot R.
destruct(YY2 off I)as(spec&Tin&_&Eq);subst off.
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&q&post&E& ((_&Sl) &_)).
assert(Iq:List.In q fresh)by(rewrite E;apply in_elt).
assert(q=r)by(apply(Yba s hp hp q r(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))(proj1 R));congruence).
congruence. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj(ex_intro _ stop(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm New))))(conj _(conj Et Cv))))))).
- refine(Yf2t s t tx floor log kbuf address prior(w2n rn)hp stop Dir H Pt At(conj Grow Max)ltac:(lia)Dom Byte _ TxK Jc _).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros r R Hit;apply(Row r);apply in_or_app.
destruct Hit as[Slot|Reg];[right;exact(Member 32 r ltac:(cbn;auto)Slot R)|left].
destruct(Cv _ Reg)as(q&I&E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(Yba s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab&key&val&A&B&C&Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off&I&Addr&Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(YeY4 s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+intros off r I Slot R;apply(Row r);apply in_or_app;right;exact(Member off r ltac:(cbn in I|-*;tauto)Slot R).
+exact Txc.
+intros i off Lt[->| ->];apply Jc;lia.
Qed.
Theorem Yf2v {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YD tx 72 a ->memory t a=memory s a) -> (forall a,YD log YP a ->memory t a=memory s a) -> (Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Yv0 t bs pl rows n bo arr tx log builder msg fence first L/\ forall r,List.In r(L++fresh) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->Yks t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Rows Lay New Grow After Dom Byte Keys TxK Keep Frame.
destruct(Yf2u s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Rows Lay New Grow After Dom Byte Keys TxK Keep Frame)as(prior& (rn&State) &Floor).
exists prior;split;[exists rn,L;exact State|exact Floor].
Qed.
End Qvo.
Module Qb9Y.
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
Import QaD QbV Qb8k Qbm Qb5 Qas QeH Qld QoW QZ QeB Qc2 QeR QQ Qbe Qbi QbO QcF Qbh QaJ QBX Qau Qat Qyq Qae Qa9 QbE Qa0 QcC Qad.
Open Scope N_scope.
Theorem Yf2w {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:mapped s ->YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n tx ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->List.Forall2(YaU t bs)(block_rows++[YaL])os -> (forall a,w2n log<=w2n a ->w2n a+8<=ceiling ->memory t a=memory s a) ->w2n tx+72<=ceiling ->List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s hp r) -> (forall r,List.In r(os++fs) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->YFP t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before Accounts K Dom Byte DirLo IxLo TxLo BlockWord Write TxLow Bl Tr Ready0 RowWords.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(old=os).
{ apply(YtW s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(YtW s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,YeW s hp dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof(proj1 Reads b len Piece).
pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Ywb s hp dir parts records zones floor Cat Floor b len Piece).
apply Write;lia. }
assert(Ix:YaB t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(Cap b len Seg);destruct(Ydw s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+exact BlockWord.
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YlZ s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeDn s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
Import lemmas.
Import panLang.
Import Parameters.
  Theorem Yf2x {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:mapped s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx -> (forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->Yhe t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first top old fresh warm -> (forall r b len a,List.In r((old++fresh)++warm) ->YV r b len ->YD b len a ->memory t a=memory s a) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early Post LK.
pose proof Post as(_&_&_&_&_&_&_&_&_&_&Bt&Tt&Wt&_).
pose proof Lay as(Hs&AlL&LimL&BsTx&TxEnd&FM&MF&FH&_&_&L1&L2&L3&GrL&_).
assert(RL:forall r,List.In r((old++fresh)++warm) ->Ybl s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- destruct Rt as(h0&o&f&w&Ptr&_&_&_&_&_&_&_&_&_&O1&F1&W1&G1&U&Bounds).
assert(h0=hp)by(unfold Yn in Ptr,Hs;rewrite Hs in Ptr;now injection Ptr);subst h0.
assert(RC:forall r,List.In r((o++f)++w) ->Ybl s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(YtW s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(YtW s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(YtW s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w.
exists top,old,fresh,warm.
refine(conj Hst(conj Al(conj(proj2 Span)(conj BsTx(conj TxEnd(conj FM(conj MF(conj(N.le_trans _ _ _ FH(proj1 Span))_)))))))).
destruct Post as(_&_&_&_&_&_&_&_&BG' &TG' &_).
refine(conj BG'(conj TG'(conj Bt(conj Tt(conj Wt(conj _(conj U _))))))).
+exact(YlZ s t hp top _ _ G1(proj1 Span)Dom Be LK).
+intros b len O;specialize(Bounds b len O);lia.
- assert(Ready:forall r,List.In r(old++fresh) ->Ybl s hp r)by(intros r I;apply RL;apply in_or_app;now left).
split.
+apply(Yf2w s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst(proj1 Span)ltac:(lia)BsTx Ac(Names false)Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;exact(LK r b len a(in_or_app _ _ _(or_introl I))Seg C).
+assert(h=hp)by(unfold Yn in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:YaB t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Be).
intros b len a Seg C;destruct(Ydw s hp st b len(conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold YD in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Yba t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct Post as(_&_&_&_&_&_&_&_&_&_&Bv&Tv&_&Gr&_).
assert(Rv:forall r,List.In r(old++fresh) ->Ybl t top r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(YtW t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(YtW t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
Theorem Yf2y {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:mapped s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx -> (forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) -> (forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early LK.
refine(Yf2x s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early _ _).
- exact(Ysg s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK).
- intros r b len a I Seg C;apply LK;right;right;right;exists r,b,len;auto.
Qed.
Lemma Yf2z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(k:word 64)size:mapped s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->w2n k+size<=w2n log ->(w2n k+size<=w2n bs \/w2n bs+80<=w2n k) -> (exists b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len/\ w2n b<=w2n k/\w2n k+size<=w2n b+len) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n k)size ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair(hp&old&fresh&warm&Lay)FL Arr Tx High Gap(b&len&R&Low&End)G D B W.
pose proof Lay as(H&A&Cap&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
refine(Yf2y s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp old fresh warm M Pair Lay _ A(conj(N.le_refl _)Cap)_ _ _ _ D B FL Arr Tx _ _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite G.
- intros a Above _;apply W;lia.
- intros a[Bs|[T|[Msg|(r&c&l&I&Seg&Cell)]]];apply W;unfold YD in*;try lia.
pose proof(proj2(proj1 Gr r I)b len c l R Seg)as Apart;unfold YU in Apart;lia.
Qed.
End Qb9Y.
Module Qb9Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QZ QT QRw QDW Qvo Qb9X Qaa QaE Qx2 QnT QeR QcF Qau Qat QcU.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Definition Yf30 {F}(s t:state 64 F)tx hp:=forall off r,List.In off[16;32;48;64] ->Yl s tx off=Word(Yo r) ->YaT s hp r ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a.
Theorem Yf31 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yhe t bs pl rows n bo arr tx log builder msg fence first stop old' fresh' warm' ->w2n hp<=w2n stop ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YD tx 72 a ->memory t a=memory s a) -> (forall a,YD log YP a ->memory t a=memory s a) ->Yv0 t bs pl rows n bo arr tx log builder msg fence first L ->Yf30 s t tx hp -> (forall r,List.In r L ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior& (rn&N&Cap&Dir&Hist&_&OH&Ext&Cv) &Floor)Lay New Grow After Dom Byte Keys TxK Keep Et Mutable Row.
pose proof Lay as(H&_&_&_&TX&FM&MF&FH&_&_&_&Tx&_&Gr&_).
pose proof New as(Pt&At&Max&_).
pose proof(w2n_lt hp)as Top.
assert(Txc:forall i,i+8<=72 ->Yl t tx i=Yl s tx i).
{ intros i I;unfold Yl;apply TxK;unfold YD;rewrite Yq by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->Yl t(YhU log i)off=Yl s(YhU log i)off).
{ intros i off Lt O;destruct(YzS log i ltac:(lia)ltac:(lia))as(P&Q).
unfold Yl;apply Keep.
unfold YD;rewrite Yq by lia;lia. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj(ex_intro _ stop(ex_intro _ old'(ex_intro _ fresh'(ex_intro _ warm' New))))(conj _(conj Et Cv))))))).
- refine(Yf2t s t tx floor log kbuf address prior(w2n rn)hp stop Dir H Pt At(conj Grow Max)ltac:(lia)Dom Byte _ TxK Jc _).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros r R[Slot|Reg];[exact(Mutable 32 r ltac:(cbn;auto)Slot R)|apply(Row r)].
destruct(Cv _ Reg)as(q&I&E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(Yba s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab&key&val&A&B&C&Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off&I&Addr&Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(YeY4 s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+intros off r I Slot R;exact(Mutable off r ltac:(cbn in I|-*;tauto)Slot R).
+exact Txc.
+intros i off Lt[->| ->];apply Jc;lia.
Qed.
End Qb9Z.
Module Qb9a.
Import Base.
Import words.
Import panSem.
Import QDW QeR QaJ QaD QbO Qbh Qat Qau Qa9.
Open Scope N_scope.
Theorem Yf32 {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first hp group r b len:Ydn s hp(YS bs pl rows n bo arr tx log builder fence first)group ->List.In r group ->YV r b len ->w2n bs+80<=w2n b.
Proof.
intros Group Member Seg.
destruct(proj1 Group r Member)as((Base&_&Stride&Ready) &Sep).
pose proof(YcE s hp _ _ _ _ Ready Base Stride b len Seg)as(Low&Width&End).
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
pose proof(Sep(n2w 88)_ b len Prefix Seg)as Apart.
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.
Theorem Yf33 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->List.In r(L++(old++fresh)++warm) ->YV r b len ->w2n bs+80<=w2n b.
Proof.
intros Layout Ext Member Seg.
destruct(Ext hp old fresh warm Layout)as(Group&_).
eapply Yf32;[exact Group|exact Member|exact Seg].
Qed.
Import QTo QJ2 Qae QcU.
Theorem Yf34 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs<=w2n log ->YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n bs<=w2n a.
Proof.
intros(hp&old&fresh&warm&Layout)Log Fp.
change(Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&Bs&Tx&Fence&_&_&_&_&_&_&_&Group&_).
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YD in*;try lia.
assert(Bound:w2n bs<=w2n b);[|lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- pose proof(Yf33 s bs pl rows n bo arr tx log builder msg fence first h os fs ws L r b len Lay Ext I Seg);lia.
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y8i s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg);lia.
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yo r) /\YaT s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qb9a.
Module Qb9b.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ Qae QJ Qaf QQ QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qau Qbm Qaz Qaa QaT Qat QhN QU QJ Qef.
Import alignment.
Import Qb6m Q2U QaJ.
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
Import QN QT QU QQ QaQ Qaa QiF Qef QJ Qaf Qnj QG Qha QgV Qae Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QrA Qau QZ4 QZI QaNF Qok Qkb QNJ Qb6n QpZ QEH QO7 Qa0 Qag Qdf Qb6m Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwm.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
  Theorem Yf35 {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "src")(Yo src) ->Ya en(strlit "dst")(Yo dst) ->List.In src(old++o1++o2) ->Yaw src=Yaw dst ->YaB s hp dst ->Yh7 s hp owns bs ts arr old(o1++dst::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->exists h a,w2n hp<=w2n h/\Yh7 t h owns bs ts arr old(o1++Yd7 dst a::o2) /\ YaB t h(Yd7 dst a) /\ forall b n x,Yop owns(old++o1++o2)b n ->YD b n x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst)by(change(YaB(Yj en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Ydn en hp owns(dst::rows)).
{ apply(YWk s en hp owns _ Fen);exact(YeXR s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yau(YEz bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->Yo dst<>Yo q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
assert(GB:forall b n,YEz bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Yds;lia. }
destruct(Yewz initial en fin hp owns(YEz bs arr)dst rows src rv M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)as(h&a&Hf&Af&Range&_&ReadyNew&Grp2&Gap2&Frame).
assert(DomR:memaddrs t=memaddrs s).
{ change(memaddrs(Yj t)=memaddrs(Yj s));rewrite Ft,<-Fen;change(memaddrs fin=memaddrs en).
exact(proj1(evaluate_invariants _ _ _ _ Eu)). }
assert(ByteR:be t=be s).
{ change(be(Yj t)=be(Yj s));rewrite Ft,<-Fen;change(be fin=be en).
exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Eu)))). }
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
set(others':=o1++Yd7 dst a::o2).
assert(InEq2:forall x,List.In x(Yd7 dst a::rows) <->List.In x(old++others')).
{ intros x;unfold rows,others';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yn t h)by(change(Yn(Yj t)h);rewrite Ft;exact Hf).
assert(ReadyT:YaB t h(Yd7 dst a))by(change(YaB(Yj t)h(Yd7 dst a));rewrite Ft;exact ReadyNew).
exists h,a;split;[exact(proj1 Range)|split;[|split;[exact ReadyT|exact Keep]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(Yex3 s t bs _ old old);[|exact Bind|apply Yex4].
intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yl;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(Yewv spec I)]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
assert(Cell:Yl t ts(record_offset spec)=Word(Yo q)).
{ unfold Yl in*;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YDh spec I)]. }
apply List.in_app_or in Iq;destruct Iq as[Iq|[<-|Iq]].
- exists q;split;[unfold others';apply List.in_or_app;left;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]].
- exists(Yd7 dst a);split;[unfold others';apply List.in_or_app;right;left;reflexivity|].
split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]].
- exists q;split;[unfold others';apply List.in_or_app;right;right;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;assert(Rr:YaB s hp r)by exact(ReadyOld r I).
destruct Rr as(Base&W&Wide&Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeXR t h owns _ _ InEq2);exact(YWk fin t h owns _ Ft Grp2)|].
split.
{ unfold others';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
End Qb9b.
Module Qb9c.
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
Import Qa9 QaL QaT Qat QU QJ Qef.
Import alignment.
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
Import QN QT QU QaQ QiF Qef Qbg QJ Qnj Qha QgV Qkb Qab.
Import alignment.
Import QiP QmI Qpj QZ.
Import Qkb Qa9 Qat QaT QaX QJ Qe6 Qfg QaL Q86 Qt2 Qjj Qa1.
Open Scope N_scope.
Local Opaque Yi guestAst.
  Definition Yf36 {F}(s:state 64 F)(tab:word 64)(P:word 64->Prop):=exists count order nodes,Yan s tab 24 count/\Yan s tab 48 order/\Yan s tab 40 nodes/\ forall j,w2n j<w2n count ->exists i v,memory s(Yf8 order j)=panSem.Word i/\ memory s(Yb6 nodes i(n2w 8))=panSem.Word v/\P v.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Local Opaque evaluate.
Lemma loaded_word {F}(s:state 64 F)e p w v:eval s e=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A M L;cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f is_wf_shape]in L.
destruct(classical_dec _)in L;[rewrite M in L;injection L as<-;reflexivity|discriminate L].
Qed.
Theorem Yf37 {F} (s t:state 64 F)tab nodes ord index leaf w ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yan s tab 40 nodes ->Yan s tab 48 ord ->memory s(Yf8 ord index)=Word leaf ->memory s(Yb6 nodes leaf(n2w 8))=Word w ->evaluate(YblV,s)=(Some(panSem.Return ret),t) ->exists key,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w].
Proof.
intros T I[ND NC]O Cell Val Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl&u&L&E& ->).
change(eval s(panLang.Load One YblW)=Some vl)in L.
pose proof(YblX _ _ _ _ _ T I O Cell vl L)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E)as(vs&u2&S&E2& ->).
destruct(returned_decl _ _ _ _ _ _ _ E2)as(vk&u3&K&E3& ->).
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v&u4&V&R& ->).
set(a:=set_var(strlit "keyp")vk(set_var(strlit "stride")vs(set_var(strlit "leaf")(ValWord leaf)s)))in*.
assert(Ta:Ya a(strlit "t")tab)by(do 3(apply Yat;[discriminate|]);exact T).
assert(La:Ya a(strlit "leaf")leaf)by(do 2(apply Yat;[discriminate|]);apply YaS).
assert(A:eval a(Op Add[Ye9 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)]) =Some(ValWord(Yb6 nodes leaf(n2w 8)))).
{ cbn[eval extra.OPT_MMAP];rewrite(YdB a tab 40 nodes Ta ND NC),La.
change(Some(ValWord(nodes+((leaf*n2w 32)+(n2w 8+n2w 0)))%w)=Some(ValWord(Yb6 nodes leaf(n2w 8)))).
rewrite(proj1 WORD_ADD_0);reflexivity. }
change(eval a(panLang.Load One(Op Add[Ye9 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)]))=Some v)in V.
pose proof(loaded_word a _ _ w v A Val V)as ->.
rewrite evaluate_eqn in R;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_)in R;[injection R as<- _|discriminate R].
eexists;reflexivity.
Qed.
  Lemma Yf38 {F}(s t:state 64 F)tab P:memaddrs t=memaddrs s ->(forall a,memory t a=memory s a) ->Yf36 s tab P ->Yf36 t tab P.
Proof.
intros D Mem(count&order&nodes& (CD&CC) & (OD&OC) & (ND&NC) &Each).
exists count,order,nodes;unfold Yan,Yl in*;rewrite D,!Mem.
split;[exact(conj CD CC)|split;[exact(conj OD OC)|split;[exact(conj ND NC)|]]].
intros j L;destruct(Each j L)as(i&v&A&B&Pv);exists i,v;rewrite !Mem;exact(conj A(conj B Pv)).
Qed.
End Qb9c.
Module Qb9d.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QZ QJ Qaf QY QbY Qab Qh5 QN QT QaX QvP.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 QaT Qat QJ Qfc Qgj Qef.
Import alignment.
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
Import QN QT QaQ QiF Qef QJ Qaf Qnj Qha QgV QY Qkb Qab.
Import alignment.
Import QiP QZ.
Import Qkb QpZ Qa9 Qat QaT QaX QJ Qwm.
Open Scope N_scope.
Import QarJ QJQ Qav Qax8 Qfc QB3.
Local Opaque Yi guestAst.
  Definition Yf39(p:prog 64):=match p with|DecCall k _ f(Var Local o::_)_=>bool_decide(k=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(o=strlit "outer") |_=>false end.
Example storage_local_checks:forallb(YaD Yf39 Ye01)(functions guestAst)=true/\ local_path_check(strlit "outer")Ye01 storage_loop=true/\local_path_check(strlit "bouter")Ye01 storage_loop=true/\ Yf39 storage_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example storage_body_iteration:storage_body=YS6.
Proof. reflexivity. Qed.
Definition Yf3A:exp 64:=match Yuo with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yf3B:exp 64:=match Yex8 Yuo with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yf3C:exp 64:=match Yex8(Yex8 Yuo)with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yf3D:exp 64:=match Yex8(Yex8(Yex8 Yuo))with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example storage_declarations:Yuo=Dec(strlit "outer")One Yf3A(Dec(strlit "bouter")One Yf3B(Dec(strlit "cap")One Yf3C(Dec(strlit "i")One Yf3D storage_seq))) /\ Yf3A=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]) /\ Yf3B=panLang.Load One(Op asm.Add[Var Global(strlit "bs");panLang.Const(n2w 32)]).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yf3E {F}(s4 s:state 64 F)k:code s4=Yi ->reached storage_loop s4 storage_body s ->k=strlit "outer" \/k=strlit "bouter" ->FLOOKUP(locals s)k=FLOOKUP(locals s4)k.
Proof.
intros C R K;destruct storage_local_checks as(Closed&Lo&Lb&Mark).
destruct K as[-> | ->].
- exact(YblA Yf39 Ye01 _ storage_loop s4 Closed C Lo storage_body s R Mark).
- exact(YblA Yf39 Ye01 _ storage_loop s4 Closed C Lb storage_body s R Mark).
Qed.
  Theorem Yf3F {F}(root:prog 64)(start y z:state 64 F)(P:panSem.v 64->panSem.v 64->state 64 F->Prop)ret:code start=Yi ->reached root start Yuo y -> (forall o b,eval y Yf3A=Some o ->eval y Yf3B=Some b ->P o b(Yj y) /\ forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YXt r ->P o b(Yj s) ->P o b(Yj t)) ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->exists o b,P o b(Yj z).
Proof.
intros C R Obl Run.
destruct storage_shapes as(_&Sq&Sl&Se).
destruct storage_declarations as(S1&_&_).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1&l1&O1&_&R1&E1& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2&l2&O2&_&R2&E2& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3&l3&_&_&R3&E3& ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4&l4&_&_&R4&E4& ->).
assert(Ob:eval y Yf3B=Some v2)by(rewrite<-O2;reflexivity).
destruct(Obl v1 v2 O1 Ob)as(Py&Body).
set(s4:=set_var(strlit "i")v4(set_var(strlit "cap")v3(set_var(strlit "bouter")v2(set_var(strlit "outer")v1 y))))in*.
assert(C4:code s4=Yi)by exact(YN _ _ C _ _ R4).
assert(Lo:FLOOKUP(locals s4)(strlit "outer")=Some v1)by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb:FLOOKUP(locals s4)(strlit "bouter")=Some v2)by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop s4)by(eapply reached_child;[exact R4|apply seq_left_run]).
assert(Inner:YHg storage_loop s4(P v1 v2)storage_body).
{ intros s t r Rs E N Ps.
apply(Body s t r(reached_trans _ _ _ _ _ _ RL Rs));[| |exact E|exact N|exact Ps].
- rewrite(Yf3E s4 s _ C4 Rs(or_introl eq_refl));exact Lo.
- rewrite(Yf3E s4 s _ C4 Rs(or_intror eq_refl));exact Lb. }
pose proof(Ybl8 storage_loop s4(P v1 v2)storage_guard storage_body Inner)as LoopFrame;rewrite<-Sl in LoopFrame.
exists v1,v2.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,s4))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P v1 v2(Yj u));exact(LoopFrame _ _ _(reached_root _ _)Loop Logic.I Py).
- pose proof(LoopFrame _ _ _(reached_root _ _)Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _<-.
exact Pu.
Qed.
Lemma Yf3G {F}(s:state 64 F)g base w:FLOOKUP(globals s)g=Some(ValWord base) ->eval s(panLang.Load One(Op asm.Add[Var Global g;panLang.Const(n2w 32)]))=Some(ValWord w) ->Yl s base 32=panSem.Word w.
Proof.
intros G Read;apply(YlY s(Op asm.Add[Var Global g;panLang.Const(n2w 32)])(base+n2w 32)%w w);[|exact Read].
cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w 32+n2w 0))%w)=Some(ValWord(base+n2w 32)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
  End Qb9d.
Module Qb9e.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QJ QbY Qab Qh5 QN QT QaX QvP.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qaj Qdb QaT Qat QU QJ Qgj Qef.
Import alignment.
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
Import QN QT QU Qaj Qdb QaQ QiF Qef QJ Qnj Qha QgV Qkb Qab.
Import alignment.
Import QiP.
Import Qkb Qa9 Qat QaT QaX QJ Q86.
Open Scope N_scope.
Import Qb9c Qax8 Qax5 Qgj QJ Qdb Qab Q86.
Local Opaque Yi guestAst evaluate.
Example item_read_only:YmY no_reads(Yh guestFn_htab_item)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma item_result {F}(s t:state 64 F)tab index P ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yf36 s tab P ->evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w] /\P w.
Proof.
intros T I(count&order&nodes&C&O&N&Each)Run.
destruct(Yblb s t tab index count _ T I C Run)as[Empty|(Lt&Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf&w&Cell&Val&Pw).
destruct(Yf37 s t tab nodes order index leaf w _ T I N O Cell Val Tail)as(k& ->).
exists k,w;split;[reflexivity|exact Pw].
Qed.
  Lemma Yf3H {F}(u z:state 64 F)r:evaluate(YeGz,u)=(r,z) ->YXt r ->Yj z=Yj u \/exists w r1 z1,eval u YeGy=Some(ValWord w) /\w<>n2w 0/\ evaluate(YHK,u)=(r1,z1) /\YXt r1/\Yj z=Yj z1.
Proof.
intros E N;unfold YeGz in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If YeGy YHK Skip,u))as[r0 m]eqn:B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval u YeGy)as[[[w]| | ]|]eqn:G;try solve[injection B as<- <-;injection E as<- <-;exact(False_ind _ N)].
destruct(negb _)eqn:Z.
- apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
right;exists w.
destruct r0 as[r0|].
+injection E as E1 E2;subst r z;exists(Some r0),m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact N|reflexivity]]]].
+exists None,m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact Logic.I|]]]].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals m)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[reflexivity|exact(False_ind _ N)].
- left;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;injection B as<- <-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals u)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[reflexivity|exact(False_ind _ N)].
Qed.
Lemma one_nonzero:@n2w 64(1)<>n2w 0.
Proof. intro X;pose proof(f_equal w2n X)as Y;vm_compute in Y;discriminate Y. Qed.
  End Qb9e.
Module Qb9f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat QaJ Qbh QaL QT QU QN Qha Qab QaT QJ Qau Qaa Qaf.
Import QKz Qef Qax5.
Import Qvg SiteTracker.
Import Permutation.
Import Qax8 Qe6 Qfg QZ.
Import lemmas.
Import Qb9c Qb9d Qb9e.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yf3I {F}(s t:state 64 F)hp r P:Yf36 s(Yo r)P ->Ybl t hp r ->memaddrs t=memaddrs s -> (forall b n a,YV r b n ->YD b n a ->memory t a=memory s a) ->Yf36 t(Yo r)P.
Proof.
intros(count&order&nodes&C&O&N&Each)(Base&W&Wide&Rep)Dom Keep.
set(a:=table_arrays_at r)in*;set(cap:=Yde a)in*.
pose proof(YcE t hp _ _ _ _ Rep Base Wide)as Bounds.
destruct Rep as(Min&_&_&_&End&pos&next&live&slots&Lay&_&_&_&Next&Live&Shape).
destruct Lay as((Head&NodeEnd&OrderEnd) &_&_&Pc&_&_&_&_&Nd&Count&Ord).
assert(Slot:forall off v,off<=48 ->Yan s(Yo r)off v ->Yan t(Yo r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yl in*;rewrite<-V;apply(Keep(Yo r)88);[left;auto|]].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Slot 24 _ ltac:(lia)C)as Ct;pose proof(Slot 48 _ ltac:(lia)O)as Ot;pose proof(Slot 40 _ ltac:(lia)N)as Nt.
pose proof(proj2 Count)as Eq;rewrite(proj2 Ct)in Eq;injection Eq as ->.
pose proof(proj2 Ord)as Eq;rewrite(proj2 Ot)in Eq;injection Eq as ->.
pose proof(proj2 Nd)as Eq;rewrite(proj2 Nt)in Eq;injection Eq as ->.
exists pos,(array_order a),(array_nodes a);split;[exact Ct|split;[exact Ot|split;[exact Nt|]]].
intros j I.
destruct Shape as[(Empty&_)|(_&root&tag&Index&_)];[rewrite Empty in I;change(w2n j<0)in I;lia|].
destruct Index as(_&_&_&_&_&_&_&_&Rows);destruct(Rows j I)as(i&Select&L).
specialize(Live i L);fold a cap in End,NodeEnd,OrderEnd,Pc,Next.
destruct(Each j I)as(i0&v&Get&Val&Pv).
assert(OrdKeep:memory t(Yf8(array_order a)j)=memory s(Yf8(array_order a)j)).
{ apply(Keep(array_order a)((cap+1)*8));[right;right;right;auto|].
unfold YD,Yf8;fold a;rewrite<-(n2w_w2n j)at 1 2;rewrite !word_mul_n2w,!Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite OrdKeep,Get in Select;injection Select as<-.
exists i0,v;split;[rewrite OrdKeep;exact Get|split;[|exact Pv]].
rewrite<-Val;apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold YD;fold a;rewrite(YsI _ _ _ cap)by(change(w2n(n2w 8:word 64))with 8||idtac;pose proof(w2n_lt hp);lia).
change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Import Qpa QqF Qsd Qabz Qdr Q86 QKz Qax8 Qax5 Qgj Qdb Qab Qvg Qwm.
  Lemma Yf3J {F}(s t:state 64 F)tab index keys stride P ret:Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Yan s tab 32 keys ->Yan s tab 8 stride ->Yf36 s tab P ->evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord w] /\P w/\YiB s tab key.
Proof.
intros T I K S(count&order&nodes&C&O&N&Each)Run.
destruct(Yblb s t tab index count _ T I C Run)as[Empty|(Lt&Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf&w&Cell&Val&Pw).
destruct(Yf37 s t tab nodes order index leaf w ret T I N O Cell Val Tail)as(k& ->).
destruct(YblY s t tab keys stride order index leaf _ T I K S O Cell Tail)as(v&Ev).
injection Ev as ->_.
exists(keys+leaf*stride)%w,w;split;[reflexivity|split;[exact Pw|]].
exists index,count,keys,stride,order,leaf;auto 8.
Qed.
  Lemma Yf3K {F}(s:state 64 F)hp r P:YaB s hp r ->Yhr s(Yo r)(n2w(Yaw r)*n2w 8)%w P ->YmE s(Yo r)P.
Proof.
intros(_&_&_&Cont)(nodes&next' &N40&N64&Alloc).
destruct Cont as(_&_&_&_&_& [(_&_&Empty)|(pos&next&RR&_)]);[left;exact Empty|right].
pose proof RR as((Lay&Head) &_).
destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(_&Nx).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as<-.
pose proof(proj2 N64)as E;rewrite Nx in E;injection E as<-.
apply(YbnC _ _ _ _ _ _ _ _ _ _ P RR).
rewrite<-word_mul_n2w;exact Alloc.
Qed.
  Definition Y5v(others:list table_instance)(v:word 64):=exists q,List.In q others/\Qat.Yo q=v/\Yaw q=32.
Definition YH6 {F}(s:state 64 F)hp(others:list table_instance)(v:word 64):=exists q,List.In q others/\Qat.Yo q=v/\Yaw q=32/\YaB s hp q.
Definition Yf3L {F} owns bs ts arr(o b:panSem.v 64)(s:state 64 F):=exists h old others(Src:word 64->Prop)bw ow,Yh7 s h owns bs ts arr old others/\ b=ValWord bw/\Yl s bs 32=panSem.Word bw/\o=ValWord ow/\Yl s ts 32=panSem.Word ow/\ (forall v,Src v ->Y5v others v/\v<>ow) /\ Yhr s bw(n2w 20*n2w 8)%w(fun v=>YH6 s h others v/\~Src v/\v<>ow) /\ Yf36 s ow Src/\(forall r,List.In r old ->Yo r=bw ->YEv s r).
Definition YKV {F} owns bs ts arr o b(s:state 64 F):=exists x,Yj x=Yj s/\Yf3L owns bs ts arr o b x.
Lemma Yf3M {F} owns bs ts arr o b(s t:state 64 F):Yj t=Yj s ->YKV owns bs ts arr o b(Yj s) ->YKV owns bs ts arr o b(Yj t).
Proof. intros E(x&Fx&I);exists x;split;[rewrite E;exact Fx|exact I]. Qed.
  Definition Yf3N {F} owns bs ts arr(o b:panSem.v 64)(key src:word 64)(s:state 64 F):=exists x h old others(Src:word 64->Prop)bw ow,Yj x=Yj s/\Yh7 x h owns bs ts arr old others/\ b=ValWord bw/\Yl x bs 32=panSem.Word bw/\o=ValWord ow/\Yl x ts 32=panSem.Word ow/\ (forall v,Src v ->Y5v others v/\v<>ow) /\ Yhr x bw(n2w 20*n2w 8)%w(fun v=>YH6 x h others v/\~Src v/\v<>ow) /\ Yf36 x ow Src/\(forall r,List.In r old ->Yo r=bw ->YEv x r) /\ Src src/\YiB x ow key.
Lemma Yf3O {F}(s:state 64 F)hp r:Ybl s hp r ->exists keys stride,Yan s(Yo r)32 keys/\Yan s(Yo r)8 stride.
Proof.
intros(_&_&_&Rep);destruct Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as(_&_&_&_&_&_&S8&S32&_&_&_);do 2 eexists;exact(conj S32 S8).
Qed.
  Lemma Yf3P {F}(s:state 64 F)h owns bs ts arr old others ow:Yh7 s h owns bs ts arr old others ->Yl s ts 32=panSem.Word ow ->exists q,List.In q others/\Yo q=ow/\Ybl s h q.
Proof.
intros T Cell;destruct T as(_&_&_&_&_&_&Tx&_& (Items&_) &_).
destruct(Tx(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(q&In& ((_&Slot) &_)).
exists q;split;[exact In|split].
- cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
- exact(proj1(Items q(List.in_or_app _ _ _(or_intror In)))).
Qed.
Lemma Yf3Q {F}(x y:state 64 F):Yj x=Yj y ->memaddrs y=memaddrs x/\forall a,memory y a=memory x a.
Proof. intros E;split;[exact(eq_sym(f_equal(@memaddrs 64 F)E))|intros a;exact(eq_sym(f_equal(fun st=>memory st a)E))]. Qed.
Lemma slot_same {F}(x y:state 64 F)tab off v:memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->Yan x tab off v ->Yan y tab off v.
Proof. intros D M[A C];split;[rewrite D;exact A|unfold Yl in*;rewrite M;exact C]. Qed.
Lemma Yf3R {F}(x y:state 64 F)tab key:memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->YiB x tab key ->YiB y tab key.
Proof.
intros D M(i&count&keys&stride&ord&leaf&C&L&K&S&O&Cell&E).
exists i,count,keys,stride,ord,leaf;split;[exact(slot_same x y _ _ _ D M C)|split;[exact L|split;[exact(slot_same x y _ _ _ D M K)|split;[exact(slot_same x y _ _ _ D M S)|split;[exact(slot_same x y _ _ _ D M O)|split;[rewrite M;exact Cell|exact E]]]]]].
Qed.
  Theorem Yf3S {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b:code start=Yi -> (forall u v r flag key src,reached root start YHK u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YHK,u)=(r,v) ->YXt r ->Yf3N owns bs ts arr o b key src(Yj u) ->YKV owns bs ts arr o b(Yj v)) ->forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YXt r ->YKV owns bs ts arr o b(Yj s) ->YKV owns bs ts arr o b(Yj t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(YN _ _ C0 _ _ R)as C.
unfold YS6 in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(YeH0 s pc ls sh C Entry)as(-> &aw&idx&Ho&Lt&Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YeGz,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:Yj u0=Yj en)by exact(YCM(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9e.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yj u=Yj s)by(change(Yj u0=Yj s);rewrite Same;reflexivity).
assert(Ru:reached root start YeGz u)by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yj z'=Yj u ->YKV owns bs ts arr o b(Yj z')).
{ intros z' Fz;apply(Yf3M _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(Yf3H u z r' Tail N)as[Fz|(w&r1&z1&G&Nz&Arm1&N1&Fz)]; [change(YKV owns bs ts arr o b(Yj z));exact(Back z Fz)|].
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf3Q x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf3P x0 h owns bs ts arr old others ow Tx Co)as(q&_&Aq&Rq).
destruct(Yf3O x0 h q Rq)as(keys&stride&K&S);rewrite Aq in K,S.
assert(Ien:Yf36 en ow Src)by exact(Yf38 x0 en ow Src Dm Mm Iv).
destruct(Yf3J en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)as[->|(key&src& -> &Psrc&Krow)].
- exfalso;apply Nz;cbn[YeGy eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as<-;reflexivity.
- assert(Rg:reached root start YHK u).
{ assert(Hb:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _)) (branch_run _ YHK panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(YKV owns bs ts arr o b(Yj z));rewrite Fz.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |exact Qb9e.one_nonzero|exact Arm1|exact N1|].
+cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Yf3Q en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf3R en x0 _ _ Dx Mx Krow)].
Qed.
  Lemma Y0i {F}(s t:state 64 F)hp r:YaB s hp r ->YEv s r ->memaddrs t=memaddrs s ->be t=be s -> (forall b n a,YV r b n ->YD b n a ->memory t a=memory s a) ->YEv t r.
Proof.
intros(Base&W&Wide&Cont)L Dom Byte Keep.
destruct Cont as(Min&Ak&An&Ao&End&Shape).
assert(Head:w2n(Yo r)+88<=w2n(array_nodes(table_arrays_at r))).
{ destruct Shape as[(Lay&_&_)|(pos' &next' & ((Lay&_) &_) &_)];exact(proj1(proj1 Lay)). }
destruct L as[Empty|(pos&next&live&tag&slots&root&P&Lr)].
- left;unfold YeB,Yl in*;rewrite<-Empty;apply(Keep(Yo r)88);[left;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
- right;exists pos,next,live,tag,slots,root;split;[exact P|].
exact(Yd5x s t r pos next live tag slots root Ak W Dom Byte Keep Lr).
Qed.
End Qb9f.
Module Qb9g.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ Qae QJ Qaf QQ QbY Qab Qh5 QJc Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qau Qbm Qaz QaL Qaa QaT Qat QhN QU QJ Qgj Qef.
Import alignment.
Import Q2U.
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
Import QN QT QU QQ QaQ Qaa QiF Qef Qbg QJ Qaf Qnj QG Qha QgV QeE Qae Qkb Qab.
Import alignment.
Import Qox QiP QmI Qpi Qpj QZ QaL.
Import QaZ QrA Qau Qvg QzI QZ4 QZI QaNF Qok Qkb QNJ QpZ QbE QEH Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwm Qb9b Qb9f Qax5 Q56 QZU QzI Qvg Qgj QbX QFU.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Lemma Yf3T {F}(x:state 64 F)body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]body ls rt ->body=YqM/\exists bw key,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord bw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\ FLOOKUP ls(strlit "t")=Some(ValWord bw) /\FLOOKUP ls(strlit "key")=Some(ValWord key).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Ybmu in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfI a(eq_sym H))as[bw ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(YfI k(eq_sym H))as[key ->]end.
split;[reflexivity|exists bw,key;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.
Import Qpa QeE Qbg Qfg Qae.
  Lemma Y50 {F}(s t:state 64 F)hp r bits P:YaB s hp r ->Yhr s(Yo r)bits P ->memaddrs t=memaddrs s -> (forall b n a,YV r b n ->YD b n a ->memory t a=memory s a) ->Yhr t(Yo r)bits P.
Proof.
intros(Base&W&Wide&Cont)(nodes&nx&N40&N64&Alloc)Dom Keep.
set(a:=table_arrays_at r)in*;set(cap:=Yde a)in*.
destruct Cont as(Min&Ak&An&Ao&End&Shape).
assert(Ranges:Ynf(Yo r)(array_nodes a)(array_order a)cap/\ exists next,Ydd s(Yo r)(n2w 0)next cap(table_stride r) /\w2n next<=cap+1/\ Yan s(Yo r)40(array_nodes a)).
{ destruct Shape as[(Lay&Hd&_)|(pos&next& ((Lay&Hd) &_) &Nx&_)].
- split;[exact(proj1 Lay)|exists(n2w 1);split;[exact Hd|split;[change(w2n(n2w 1:word 64))with 1;lia|]]].
destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_);exact Ns.
- split;[exact(proj1 Lay)|exists next;split;[exact Hd|split;[lia|]]].
destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_);exact Ns. }
destruct Ranges as((Head&NodeEnd&OrderEnd) &next&Hd&Nx&Ns).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as<-.
destruct(Hd 64 next(or_intror(or_introl eq_refl)))as(_&Next).
pose proof(proj2 N64)as E;rewrite Next in E;injection E as<-.
assert(Slot:forall off v,off+8<=88 ->Yan s(Yo r)off v ->Yan t(Yo r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yl in*;rewrite<-V;apply(Keep(Yo r)88);[left;auto|]].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(NodeKeep:forall i off,w2n i<=cap ->off<=24 ->memory t(Yb6(array_nodes a)i(n2w off))=memory s(Yb6(array_nodes a)i(n2w off))).
{ intros i off Li Lo.
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold YD;rewrite(YsI _ _ _ cap);[|pose proof(w2n_lt hp);lia|exact Li|rewrite Off;lia].
rewrite Off;lia. }
exists(array_nodes a),next;split;[exact(Slot 40 _ ltac:(lia)N40)|split;[exact(Slot 64 _ ltac:(lia)N64)|]].
intros i v Li L24 L8;apply(Alloc i v Li);unfold YfZ in*; [rewrite<-NodeKeep by lia;exact L24|rewrite<-NodeKeep by lia;exact L8].
Qed.
Lemma Ys0 {F}(s t:state 64 F)hp h q:YaB s hp q ->w2n hp<=w2n h ->memaddrs t=memaddrs s ->be t=be s -> (forall b n a,YV q b n ->YD b n a ->memory t a=memory s a) ->YaB t h q.
Proof.
intros(Base&W&Wide&Cont)Grow Dom Byte Keep;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp h _ _ _(table_lanes q)_ Cont Grow W eq_refl Dom Byte Keep).
Qed.
  Lemma YZM {F}(s:state 64 F)h owns bs ts arr old others bw:Yh7 s h owns bs ts arr old others ->Yl s bs 32=panSem.Word bw ->exists rb,List.In rb old/\Yo rb=bw/\Yaw rb=20/\YaB s h rb.
Proof.
intros T Cell;destruct T as(_&_&_&_&_&Bind&_&ReadyOld&_).
destruct(Ybv s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre&rb&post& -> & ((_&Slot) &Bytes&_)).
assert(In:List.In rb(pre++rb::post))by(apply List.in_or_app;right;left;reflexivity).
exists rb;split;[exact In|split;[|split;[exact Bytes|exact(ReadyOld rb In)]]].
cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
Qed.
Lemma Yf3U {F}(x:state 64 F)body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]body ls rt ->body=union_body/\exists dw sw,FLOOKUP(locals x)(strlit "binner")=Some(ValWord dw) /\eval x(RField 2(Var Local(strlit "s")))=Some(ValWord sw) /\ FLOOKUP ls(strlit "dst")=Some(ValWord dw) /\FLOOKUP ls(strlit "src")=Some(ValWord sw).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "binner")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 2(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,union_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfI a(eq_sym H))as[dw ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(YfI k(eq_sym H))as[sw ->]end.
split;[reflexivity|exists dw,sw;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.
Lemma Yf3V {F}(x y:state 64 F)tab P:Yj x=Yj y ->YmE x tab P ->YmE y tab P.
Proof. intros E O;change(YmE(Yj y)tab P);rewrite<-E;exact O. Qed.
Lemma owned_mono {F}(s:state 64 F)tab bits(P Q:word 64->Prop): (forall v,P v ->Q v) ->Yhr s tab bits P ->Yhr s tab bits Q.
Proof. intros PQ(nodes&next&N&X&A);exists nodes,next;split;[exact N|split;[exact X|intros i v L a b;exact(PQ v(A i v L a b))]]. Qed.
Lemma Yf3W(o1 o2:list table_instance)q a q':List.In q'(o1++q::o2) -> (q'=q/\List.In(Yd7 q a)(o1++Yd7 q a::o2)) \/(q'<>q/\List.In q'(o1++o2) /\List.In q'(o1++Yd7 q a::o2)).
Proof.
intros I;destruct(classic(q'=q))as[->|Ne];[left;split;[reflexivity|apply List.in_or_app;right;left;reflexivity]|right].
apply List.in_app_or in I;destruct I as[I|[E|I]].
- split;[exact Ne|split;apply List.in_or_app;left;exact I].
- exfalso;exact(Ne(eq_sym E)).
- split;[exact Ne|split;apply List.in_or_app;right;[exact I|right;exact I]].
Qed.
Lemma Yf3X {F}(x:state 64 F)k v:FLOOKUP(locals(set_var k v x))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma Y3i {F}(x:state 64 F)k j v:k<>j ->FLOOKUP(locals(set_var k v x))j=FLOOKUP(locals x)j.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. Qed.
Lemma Yf3Y {F}(s t:state 64 F)hp owns bs ts arr old others rows base len off:Yh7 s hp owns bs ts arr old others ->owns base len ->off+8<=len -> (forall b n x,Yop owns rows b n ->YD b n x ->memory t x=memory s x) ->Yl t base off=Yl s base off.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&Bounds&_)O Small Keep.
destruct(Bounds base len O)as(Lo&_&Up).
unfold Yl;apply(Keep base len);[left;exact O|].
unfold YD;rewrite Yq by(pose proof(w2n_lt(n2w 0:word 64));pose proof(w2n_lt hp);lia);pose proof(w2n_lt hp);lia.
Qed.
  Import QlC.
Definition Yf3Z {F}(initial:state 64 F)owns bs ts arr o b:=forall u2 v2 r2 flag key src,reached QG.entry_call initial Y2q u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->eval u2 YKP=Some(ValWord(n2w 1)) ->evaluate(Y2q,u2)=(r2,v2) ->YXt r2 ->Yf3N owns bs ts arr o b key src(Yj u2) ->YKV owns bs ts arr o b(Yj v2) /\Ycf owns(Yj u2)(Yj v2).
Theorem Yf3a {F}(initial:state 64 F)owns bs ts arr o b:mapped initial ->Yf3Z initial owns bs ts arr o b ->forall u v r flag key src,reached QG.entry_call initial YHK u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YHK,u)=(r,v) ->YXt r ->Yf3N owns bs ts arr o b key src(Yj u) ->YKV owns bs ts arr o b(Yj v) /\Ycf owns(Yj u)(Yj v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
pose proof(YN _ _(proj1 M)_ _ R)as C.
pose proof R as R0;unfold YHK in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(Yf3T u pc ls sh C Entry)as(-> &bw' &key' &Lbw&Ek&Lt&Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in*.
destruct(evaluate(YqM,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ Y7H u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(YIa m S1)as(f&val& ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in*.
destruct(evaluate(Y7H,u1))as[r1 z]eqn:Cont;injection E as<- <-.
assert(Ru1:reached QG.entry_call initial Y7H u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:Yj g0=Yj eg)by exact(Ysl eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached QG.entry_call initial Y2q u2)by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))Y2q u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold Y7H in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))))) (Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with Y2q in Cont.
destruct(evaluate(Y2q,u2))as[r2 z2]eqn:Body;injection Cont as<- <-.
change(YKV owns bs ts arr o b(Yj z2) /\Ycf owns(Yj u)(Yj z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite Y3i by congruence;rewrite Y3i by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite Y3i by discriminate;apply Yf3X. }
assert(G:eval u2 YKP=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold YKP;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{   assert(Back:Yj u=Yj u2)by(change(Yj u=Yj g0);rewrite Fg;reflexivity).
rewrite Back;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(Yj u=Yj g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold Y2q in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YKP Y5r Y3c,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold Y3c in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1<? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite Yf3X;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as<- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached QG.entry_call initial Ybms u3)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=Yi)by exact(YN _ _(proj1 M)_ _ Ru3).
unfold Ybms in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:QJ.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf3U u3 pc2 ls2 sh2 C3 Entry2)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in*.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(YKV owns bs ts arr o b(Yj fin) /\Ycf owns(Yj u)(Yj fin)).
assert(Ren:reached QG.entry_call initial union_body en2)by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:Yj u3=Yj u)by(change(Yj g0=Yj u);rewrite Fg;reflexivity).
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx0:Yj en2=Yj x0)by(rewrite Fx;change(Yj u3=Yj u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YH6 x0 h others v/\~Src v/\v<>ow)in Own.
destruct(YZM x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Ov:YmE x0 bw P).
{ pose proof(Yf3K x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:YmE eg bw P)by(apply(Yf3V x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(YHP eg g0 _ Run)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YJ0 eg g0 bw key' val P C Lt Lk Oven Run)as((q&Iq&Aq&Bq&Rq) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite<-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite Yf3X in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite Y3i by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:Ya en2(strlit "src")(Yo qs))by(unfold Ya;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:Ya en2(strlit "dst")(Yo q))by(unfold Ya;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
destruct(Yf35 initial x0 en2 fin fin h owns bs ts arr old o1 q o2 qs rv M Ren Fx0 eq_refl HS HD Peer ltac:(rewrite Bqs,Bq;reflexivity)Rq T Run2)as(h' &a&Grow&T2&Ready2&Keep).
assert(Dom:memaddrs fin=memaddrs x0).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run2));exact(f_equal(@memaddrs 64 F)Fx0). }
assert(Byte:be fin=be x0).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run2))));exact(f_equal(@be 64 F)Fx0). }
pose proof T as T';destruct T' as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&OB&OT).
split.
2:{ intros base len addr O Cw;change(memory fin addr=memory u addr).
rewrite(Keep base len addr(or_introl O)Cw);exact(f_equal(fun x=>memory x addr)Fx). }
exists fin;split;[reflexivity|].
exists h',old,(o1++Yd7 q a::o2),Src,bw,ow;split;[exact T2|split;[exact Eb|split]].
{ rewrite(Yf3Y x0 fin h owns bs ts arr old _ _ bs 80 32 T OB ltac:(lia)Keep);exact Cb. }
split;[exact Eo|split].
{ rewrite(Yf3Y x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia)Keep);exact Co. }
split.
{ intros w Sw;destruct(SrcP w Sw)as((q' &Iq' &A' &B') &Ne);split;[|exact Ne].
rewrite Eoth in Iq';destruct(Yf3W o1 o2 q a q' Iq')as[(-> &I2)|(_&_&I2)].
- exists(Yd7 q a);exact(conj I2(conj A' B')).
- exists q';exact(conj I2(conj A' B')). }
split.
{ apply(owned_mono fin bw _ P);[|rewrite<-Arb;apply(Y50 x0 fin h rb _ P Rrb); [rewrite Arb;exact Own|exact Dom|intros b' n x Seg Cw;apply(Keep b' n x);[right;exists rb;split;[apply List.in_or_app;left;exact Irb|exact Seg]|exact Cw]]].
intros w((q' &Iq' &A' &B' &R') &NS&NO);split;[|split;[exact NS|exact NO]].
rewrite Eoth in Iq';destruct(Yf3W o1 o2 q a q' Iq')as[(-> &I2)|(_&I1&I2)].
- exists(Yd7 q a);exact(conj I2(conj A'(conj B' Ready2))).
- exists q';split;[exact I2|split;[exact A'|split;[exact B'|]]].
apply(Ys0 x0 fin h h' q' R'(proj1(conj Grow I))Dom Byte).
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists q';split;[apply List.in_or_app;right;exact I1|exact Seg]|exact Cw]. }
pose proof T as T'';destruct T'' as(_&_&_&_&_&_&_&ReadyOld&_).
split;[|intros r' Ir Ar;apply(Y0i x0 fin h r'(ReadyOld r' Ir)(Lnk r' Ir Ar)Dom Byte);intros b' n x Seg Cw;apply(Keep b' n x);[right;exists r';split;[apply List.in_or_app;left;exact Ir|exact Seg]|exact Cw]].
destruct(Yf3P fin h' owns bs ts arr old _ ow T2 ltac:(rewrite(Yf3Y x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia)Keep);exact Co))as(qt&Iqt&Aqt&Rqt).
rewrite<-Aqt;apply(Yf3I x0 fin h' qt Src);[rewrite Aqt;exact Iv|exact Rqt|exact Dom|].
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists qt;split;[|exact Seg]|exact Cw].
apply List.in_or_app;right;apply List.in_app_or in Iqt;apply List.in_or_app.
destruct Iqt as[I|[E'|I]];[left;exact I|exfalso;apply Nw;rewrite<-Aq,<-Aqt,<-E';reflexivity|right;exact I].
Qed.
Theorem Yf3b {F}(initial:state 64 F)owns bs ts arr o b:mapped initial ->Yf3Z initial owns bs ts arr o b ->forall u v r flag key src,reached QG.entry_call initial YHK u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YHK,u)=(r,v) ->YXt r ->Yf3N owns bs ts arr o b key src(Yj u) ->YKV owns bs ts arr o b(Yj v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
exact(proj1(Yf3a initial owns bs ts arr o b M Miss u v r flag key src R Lo Lb Ls Nf E N Arm)).
Qed.
End Qb9g.
Module Qb9h.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ Qae QJ Qaf QQ Qac QbY Qab Qh5 QJc Qaz QhN QN QT QaX QvP QG Qbj.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk QcH Qau Qbi Qbm Qaz Qaa QaT Qat QhN QU QJ Qgj Qef.
Import alignment.
Import Qb6m Q2U QaJ.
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
Import QN QT QU QQ QaQ Qaa QiF Qef Qbg QJ Qaf Qnj QG Qha QgV Qae Qkb Qab.
Import alignment.
Import Qox QiP QmI Qpi Qpj QZ.
Import Qbj QaZ QrA Qau QcH Qvg QzI QZ4 QZI QaNF Qok Qkb QNJ Qb6n QpZ QbE QEH QO7 Qa0 Qag Qa6 Qdf Qb6m Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwm Qb9b Qb9e Qb9f Qax5 Q56 QZU QzI Qvg Qgj QbX Qax2 Qax1 QFU.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Import Qb9g Qax4 QaEj Qbj Qag Qax0.
Import Permutation.
Example new_keeps_records:keeps_key(strlit "ts")Yex1(Yh guestFn_htab_new)=true/\ keeps_key(strlit "bs")YdE(Yh guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yf3c {F}(s:state 64 F)hp owns bs ts arr old others:Yh7 s hp owns bs ts arr old others ->sourceBase<=w2n hp.
Proof.
intros T;pose proof T as(_&_&_&_&_&Bind&_&ReadyOld&_).
destruct(Ybv s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre&rb&post& -> &_).
destruct(ReadyOld rb ltac:(apply List.in_or_app;right;left;reflexivity))as(Base&_&Wide&Cont).
destruct(Yh1 s hp _ _ _ _ Cont Base Wide(Yo rb)88 ltac:(left;auto))as(_&_&Up);lia.
Qed.
  Theorem alloc_step {F}(s t:state 64 F)hp owns bs ts arr old others:mapped s ->Yh7 s hp owns bs ts arr old others ->evaluate(YRh,s)=(None,t) ->exists top dst,w2n hp+88<=w2n top/\Yh7 t top owns bs ts arr old(dst::others) /\ FLOOKUP(locals t)(strlit "binner")=Some(ValWord(Yo dst)) /\Yo dst=hp/\Yaw dst=32/\ YaB t top dst/\(forall r,List.In r(old++others) ->Yo r<>hp) /\ (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ (forall k,k<>strlit "binner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M T Run.
pose proof(Yf3c s hp owns bs ts arr old others T)as Base.
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT).
set(owns':=fun b n=>owns b n \/YEz bs arr b n).
assert(Grp':Ydn s hp owns'(old++others))by exact(proj2(Yewx s hp owns(YEz bs arr)_)(conj Grp Gap)).
assert(Bnd':forall b n,owns' b n ->w2n b+n<=w2n hp)by(intros b n[O|(-> & ->)];[destruct(Bounds b n O);lia|unfold Yds;lia]).
destruct(YeGt s t hp owns'(old++others)M H Base Hi Ah Grp' Bnd' Run)as(top&dst&Ht&At&Range&Hw&Adr&Bd&Sd&Rd&Ne&Grp2).
destruct(Ydh s t(Some(strlit "binner"))_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeGk _ _ _ _ _ _ D Lookup)as(-> &_).
set(en:=set_locals ls(dec_clock s))in*.
assert(Men:mapped en)by exact M.
assert(Hen:Yn en hp)by exact H.
assert(Below:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Bound;change(memory(Yj t)a=memory s a);rewrite Frame;exact(Ybo2 en mid hp rv Men Hen Hi Body a Bound). }
assert(Dom:memaddrs t=memaddrs s).
{ change(memaddrs(Yj t)=memaddrs s);rewrite Frame;exact(proj1(evaluate_invariants _ _ _ _ Body)). }
assert(Byte:be t=be s).
{ change(be(Yj t)=be s);rewrite Frame;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[->| ->].
- change(FLOOKUP(globals(Yj t))(strlit "bs")=FLOOKUP(globals en)(strlit "bs"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
exact(Yao _ _(proj1 block_pointer_after_init)(Yh guestFn_htab_new,en)(proj1 M)(proj2 new_keeps_records)_ _ Body).
- change(FLOOKUP(globals(Yj t))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals en)(strlit "ts")).
exact(Yao _ _(proj1 union_keeps_records)(Yh guestFn_htab_new,en)(proj1 M)(proj1 new_keeps_records)_ _ Body). }
assert(Cell:forall base len off,owns base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off O Small;destruct(Bounds base len O)as(Lo&_&Up);unfold Yl;apply Below.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists top,dst;split;[lia|split;[|split;[rewrite Adr;exact Hw|split;[exact Adr|split;[exact Bd|split;[exact Rd|split;[exact Ne|split;[exact Below|split;[|split;[exact Dom|exact Byte]]]]]]]]]].
2:{ intros k K;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(proj1(Yewx t top owns(YEz bs arr)_)Grp2)as(G1&G2).
split;[exact Ht|split;[exact At|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(Yex3 s t bs _ old old);[|exact Bind|apply Yex4].
intros spec I;split;[rewrite Dom;reflexivity|exact(Cell bs 80 _ OB(Yewv spec I))]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[right;exact Iq|split;[split;[rewrite Dom;exact Dq|rewrite Cell with(len:=72);[exact Gq|exact OT|exact(YDh spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;destruct(ReadyOld r I)as(B&W&Wide&Cont).
apply(Ys0 s t hp top r(conj B(conj W(conj Wide Cont)))ltac:(lia)Dom Byte).
intros b n a Seg Cw;apply Below;destruct(Yh1 s hp _ _ _ _ Cont B Wide b n Seg)as(_&_&Up).
unfold YD in Cw;lia. }
split.
{ apply(YeXR t top owns(dst::old++others));[|exact G1].
intros x;cbn[List.In];rewrite !List.in_app_iff;cbn[List.In];tauto. }
split.
{ rewrite List.map_app;cbn[List.map].
apply(Permutation_NoDup(Permutation_middle _ _ _)).
constructor;[rewrite<-List.map_app;intros Inm;apply List.in_map_iff in Inm as(r&Ar&Ir);exact(Ne r Ir(eq_trans Ar Adr))|rewrite<-List.map_app;exact ND]. }
split;[intros q I;apply G2;rewrite List.in_app_iff in I;cbn[List.In]in I;cbn[List.In];rewrite List.in_app_iff;tauto|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
Import Q79 QOw Q6a QKz QcU Qek Qsd Qbh QHF Qpa Qbg Qawz QpN QcH.
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Example set_keeps_records:keeps_key(strlit "ts")Yex1 set_body=true/\keeps_key(strlit "bs")YdE set_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma nodup_app_apart {A B}(f:A->B)l1 l2 a b:List.NoDup(map f(l1++l2)) ->List.In a l1 ->List.In b l2 ->f a<>f b.
Proof.
induction l1 as[|x l1 IH];intros ND Ia Ib E;[destruct Ia|].
cbn[List.app List.map]in ND;inversion ND as[|y ys Nx ND'];subst.
destruct Ia as[<-|Ia];[apply Nx;rewrite E;apply List.in_map;apply List.in_or_app;right;exact Ib|exact(IH ND' Ia Ib E)].
Qed.
Lemma Yf3d {F}(x y:state 64 F)tab bits P:memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->Yhr x tab bits P ->Yhr y tab bits P.
Proof.
intros D Mm(nodes&next&N&X&A);exists nodes,next;split;[exact(slot_same x y _ _ _ D Mm N)|split;[exact(slot_same x y _ _ _ D Mm X)|]].
intros i v L l24 l8;apply(A i v L);unfold YfZ in*;rewrite<-Mm;assumption.
Qed.
  Theorem Yf3e {F}(w en fin:state 64 F)top owns bs ts arr pre rb post others qt key value ret(Q:word 64->Prop):mapped en ->Yj en=Yj w ->Yh7 w top owns bs ts arr(pre++rb::post)others ->YEv w rb ->Yhr w(Yo rb)(n2w 20*n2w 8)%w Q ->Q value ->Yaw rb=20 ->List.In qt others ->Yaw qt=20 ->YiB w(Yo qt)key ->Ya en(strlit "t")(Yo rb) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(set_body,en)=(Some(panSem.Return ret),fin) ->exists stop new,w2n top<=w2n stop/\Yh7 fin stop owns bs ts arr(pre++Yd7 rb new::post)others/\ YEv fin(Yd7 rb new) /\Yhr fin(Yo rb)(n2w 20*n2w 8)%w Q/\ (forall b n x,Yop owns(pre++post++others)b n ->YD b n x ->memory fin x=memory w x) /\ memaddrs fin=memaddrs w/\be fin=be w.
Proof.
intros M Fen T Lnk Own Qv Brb Iqt Bqt Key Ht Hk Hv Run.
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Tp&OB&OT).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++rb::post)++others) <->List.In x(rb::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Irb:List.In rb((pre++rb::post)++others))by(apply InEq;left;reflexivity).
assert(Iqt':List.In qt((pre++rb::post)++others))by(apply List.in_or_app;right;exact Iqt).
assert(Hen:Yn en top)by(change(Yn(Yj en)top);rewrite Fen;exact H).
assert(ReadyRb:YaB en top rb).
{ change(YaB(Yj en)top rb);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:Ydn en top owns(rb::rows)).
{ apply(YWk w en top owns _ Fen);exact(YeXR w top owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(rb::rows) ->Yau(YEz bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->Yo rb<>Yo q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;exact I. }
assert(GB:forall b n,YEz bs arr b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n top).
{ intros b n(-> & ->);unfold Yds;lia. }
assert(Rqt:Ybl w top qt)by exact(proj1(proj1 Grp qt Iqt')).
destruct(YeGh w top qt key Rqt Key)as(Fit&Cells).
rewrite Bqt in Fit,Cells.
assert(Query:forall cell,YcI key(Yaw rb)cell ->exists b n,Yop owns rows b n/\YD b n cell).
{ intros cell Qc;rewrite Brb in Qc;destruct(Cells cell Qc)as(b&n&Seg&Cw);exists b,n;split;[right;exists qt;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
destruct(Yewy en fin top owns(YEz bs arr)rb rows key value ret ReadyRb GrpE GapE Unique Bounds GB Query ltac:(rewrite Brb;exact Fit)Hen Ah Hi M Ht Hk Hv Run)as(stop&new&Hf&Af&Range&_&Rd2&Grp2&Gap2&Frame).
assert(MemE:forall x,memory en x=memory w x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,Yop owns rows b n ->YD b n x ->memory fin x=memory w x).
{ intros b n x O C;rewrite(Frame b n x O C);exact(MemE x). }
assert(DomR:memaddrs fin=memaddrs w).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(f_equal(@memaddrs 64 F)Fen). }
assert(ByteR:be fin=be w).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(f_equal(@be 64 F)Fen). }
  assert(Trunc:YaT en top rb).
{ apply(Yh6 w en top rb(f_equal(@memory 64 F)Fen)(f_equal(@memaddrs 64 F)Fen)(f_equal(@be 64 F)Fen)).
split;[exact(proj1(proj1 Grp rb Irb))|exact Lnk]. }
assert(SizeStride:20<=table_stride rb).
{ destruct ReadyRb as(_&_&_&_&_&_&_&_&Shape);rewrite<-Brb.
destruct Shape as[(Lay&_&_)|(pos&next& ((Lay&_) &_) &_)];destruct Lay as(_&_&_&_&S&_);exact S. }
assert(RQ:YpU(Yo rb)top(array_keys(table_arrays_at rb))(array_nodes(table_arrays_at rb)) (array_order(table_arrays_at rb))(Yde(table_arrays_at rb))(Qat.table_stride rb)key 20).
{ apply Ybmb;[lia|exact SizeStride|exact Fit| |].
- intros a Qa;destruct(Cells a Qa)as(b&n&Seg&Cw).
destruct Rqt as(B&_&Wide&Rc).
destruct(YcE w top _ _ _ _ Rc B Wide b n Seg)as(_&_&Up);unfold YD in Cw;lia.
- intros a Qa Reg;destruct(Cells a Qa)as(b&n&Seg& (Lo&Up)).
assert(Ne:Yo rb<>Yo qt)by(apply Unique;unfold rows;rewrite !List.in_app_iff;tauto).
pose proof(proj2 Grp rb qt Irb Iqt' Ne)as Ap.
unfold YbmZ,Yxq in Reg.
destruct Reg as[R|[R|[R|R]]];apply R; [destruct(Ap b n(Yo rb)88 Seg ltac:(left;auto))as[X|X] |destruct(Ap b n _ _ Seg ltac:(right;left;auto))as[X|X] |destruct(Ap b n _ _ Seg ltac:(right;right;left;auto))as[X|X] |destruct(Ap b n _ _ Seg ltac:(right;right;right;auto))as[X|X]];lia. }
assert(OwnE:Yhr en(Yo rb)(n2w(Yaw rb)*n2w 8)%w Q)by(rewrite Brb;exact(Yf3d w en _ _ Q(f_equal(@memaddrs 64 F)Fen)MemE Own)).
destruct(YeIp en fin top rb key value ret Q Trunc Hen Ah Hi ltac:(rewrite Brb;exact RQ)M Ht Hk Hv Qv OwnE Run)as(TR&Own2).
assert(LinkedT:YEv fin(Yd7 rb new)).
{ destruct TR as[(Rr&L)|(nodes&order&stop' &_&_& (Rr&L))]; [rewrite(YecV fin stop top(Yd7 rb new)rb Rd2 Rr eq_refl);exact L|rewrite(YecV fin stop stop'(Yd7 rb new)_ Rd2 Rr eq_refl);exact L]. }
  assert(Slot:forall base len off',owns base len ->off'+8<=len ->Yl fin base off'=Yl w base off').
{ intros base len off' O Small;destruct(Bounds base len O)as(Lo&_&Up);unfold Yl;apply(Keep base len);[left;exact O|].
unfold YD;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals fin)k=FLOOKUP(globals w)k).
{ intros k[-> | ->].
- rewrite(Yao _ _(proj1 block_pointer_after_init)(set_body,en)(proj1 M)(proj2 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "bs"))Fen).
- rewrite(Yao _ _(proj1 union_keeps_records)(set_body,en)(proj1 M)(proj1 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "ts"))Fen). }
set(old':=pre++Yd7 rb new::post).
assert(InEq2:forall x,List.In x(Yd7 rb new::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
exists stop,new;split;[exact(proj1 Range)|split;[|split;[exact LinkedT|split;[rewrite<-Brb;exact Own2|split;[exact Keep|split;[exact DomR|exact ByteR]]]]]].
split;[exact Hf|split;[exact Af|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(Yex3 w fin bs _(pre++rb::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|exact(Slot bs 80 _ OB(Yewv spec I))].
- unfold old';apply List.Forall2_app;[apply Yex4|constructor;[repeat split|apply Yex4]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q&Iq& ((Dq&Gq) &Bq&Sq)).
exists q;split;[exact Iq|split;[split;[rewrite DomR;exact Dq|rewrite Slot with(len:=72);[exact Gq|exact OT|exact(YDh spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]];[|exact Rd2|].
all:apply(Ys0 w fin top stop r);[apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto|exact(proj1 Range)|exact DomR|exact ByteR|].
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(YeXR fin stop owns _ _ InEq2);exact Grp2|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
Import QayT.
Example htab_set_decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yf3f {F}(x:state 64 F)body ls rt:code x=Yi ->QJ.entry_call x(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]body ls rt ->body=set_body/\exists tw kw vw,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord tw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord kw) /\ FLOOKUP(locals x)(strlit "binner")=Some(ValWord vw) /\ FLOOKUP ls(strlit "t")=Some(ValWord tw) /\FLOOKUP ls(strlit "key")=Some(ValWord kw) /\FLOOKUP ls(strlit "value")=Some(ValWord vw).
Proof.
intros C(vs&Args&Look&Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[|discriminate Args].
destruct(eval x(Var Local(strlit "binner")))as[c|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,htab_set_decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_;_;_] [_;_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a|- _=>destruct(YfI a(eq_sym H))as[tw ->]end.
match goal with H:snd(_,One)=shape_of k|- _=>destruct(YfI k(eq_sym H))as[kw ->]end.
match goal with H:snd(_,One)=shape_of c|- _=>destruct(YfI c(eq_sym H))as[vw ->]end.
split;[reflexivity|exists tw,kw,vw;split;[exact A|split;[exact K|split;[exact V|split;[reflexivity|split;reflexivity]]]]].
Qed.
Lemma Yf3g {F}(x y:state 64 F)h owns bs ts arr old others:Yj x=Yj y ->Yh7 x h owns bs ts arr old others ->Yh7 y h owns bs ts arr old others.
Proof.
intros E(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&Rest).
destruct(Yf3Q x y E)as(Dm&Mm).
split;[change(Yn(Yj y)h);rewrite<-E;exact H|split;[exact Ah|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
- change(FLOOKUP(globals(Yj y))(strlit "bs")=Some(ValWord bs));rewrite<-E;exact Bs.
- change(FLOOKUP(globals(Yj y))(strlit "ts")=Some(ValWord ts));rewrite<-E;exact Ts.
- apply(List.Forall2_impl(R1:=YaU x bs));[|exact Bind].
intros spec r(Sl&Rb);exact(conj(slot_same x y _ _ _ Dm Mm Sl)Rb).
- intros spec I;destruct(TxB spec I)as(q&Iq&Sl&Rb);exists q;exact(conj Iq(conj(slot_same x y _ _ _ Dm Mm Sl)Rb)).
- intros r I;exact(ready_frame x y h r(eq_sym E)(ReadyOld r I)).
- exact(YWk x y h owns _(eq_sym E)Grp).
- exact(conj ND(conj Gap(conj Bounds Rest))).
Qed.
Lemma Yf3h {F}(s t:state 64 F)d f args r:evaluate(Call(Some(d,None))f args,s)=(r,t) ->YXt r ->r=None.
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|];[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|];[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0);[injection E as<- <-;exact(False_ind _ N)|].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[[| | | |v| |]|]u];try solve[injection E as<- <-;first[exact(False_ind _ N)|reflexivity]];destruct d as[[[]k]|];repeat match type of E with context[if ?c then _ else _]=>destruct c end;injection E as<- <-;first[exact(False_ind _ N)|reflexivity].
Qed.
Lemma Yf3i {A B}(f:A->B)pre x post rest r:List.NoDup(map f((pre++x::post)++rest)) ->List.In r(pre++post) ->f r<>f x.
Proof.
intros ND I E;rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND;rewrite<-E,<-List.map_app;apply List.in_map.
apply List.in_app_or in I;apply List.in_or_app;destruct I as[I|I];[left;exact I|right;apply List.in_or_app;left;exact I].
Qed.
Example miss_names:Y5r=Seq YRh YeGm.
Proof. reflexivity. Qed.
Import QlC.
Theorem miss_arm {F}(initial:state 64 F)owns bs ts arr o b:mapped initial ->Yf3Z initial owns bs ts arr o b.
Proof.
intros M u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm.
pose proof(YN _ _(proj1 M)_ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qb9e.one_nonzero X)|reflexivity]).
unfold Y2q in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YKP Y5r Y3c,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YRh,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(Yf3h u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(Yf3h w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached QG.entry_call initial(If YKP Y5r Y3c)u2)by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached QG.entry_call initial Y5r u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ Y5r Y3c u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached QG.entry_call initial YRh u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached QG.entry_call initial YeGm w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached QG.entry_call initial Ybms w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yj x0=Yj u2)by(rewrite Fx;reflexivity).
destruct(Yf3Q x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf3g x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
  assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YD c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcE x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YD in Cw;lia. }
destruct(YZM x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yo qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybl x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YD c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
  pose proof(YI _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeGm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf3f w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in*.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as<-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre&post&Eold).
set(P:=fun v=>YH6 x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YH6 w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:Yhr w1(Yo rb)(n2w 20*n2w 8)%w Q).
{ apply(owned_mono w1 _ _ P Q);[|apply(Y50 x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ys0 x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YiB w1(Yo qt)key)by(apply(YeGj x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YEv w1 rb)by exact(Y0i x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf3e w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
  set(w2:=set_locals(locals w1)fs)in*.
assert(Cw2:code w2=Yi)by exact(YN _ _(proj1 M)_ _ Runion).
unfold Ybms in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:QJ.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf3U w2 pc2 ls2 sh2 Cw2 Eu)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in*.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(YKV owns bs ts arr o b(Yj fu) /\Ycf owns(Yj u2)(Yj fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
assert(Ren:reached QG.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++Yd7 rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:YaB fs stop dst).
{ apply(Ys0 w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(Yf35 initial fs eu fu fu stop owns bs ts arr old' []dst others qs rv2 M Ren eq_refl eq_refl ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru)as(h3&a3&G3&T3&Ready3&Keep3).
assert(Dom3:memaddrs fu=memaddrs fs)by exact(proj1(evaluate_invariants _ _ _ _ Ru)).
assert(Byte3:be fu=be fs)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ru)))).
assert(InRows3:forall q,List.In q(old'++others) ->List.In q(old'++[]++others))by(intros q I;exact I).
assert(KeepAll:forall q c n a,List.In q others ->YV q c n ->YD c n a ->memory fu a=memory x0 a).
{ intros q c n a I Seg Cw.
rewrite(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror I))Seg)))Cw).
rewrite(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q I)Seg)))Cw).
exact(KeepX1 q c n a(List.in_or_app _ _ _(or_intror I))Seg Cw). }
assert(Irb'2:List.In(Yd7 rb new)(old'++[]++others))by(apply List.in_or_app;left;unfold old';apply List.in_or_app;right;left;reflexivity).
pose proof T2 as(_&_&_&_&_&_&_&ReadyOld2&_).
assert(Rrb2:YaB fs stop(Yd7 rb new))by(apply ReadyOld2;unfold old';apply List.in_or_app;right;left;reflexivity).
assert(KeepRb:forall c n a,YV(Yd7 rb new)c n ->YD c n a ->memory fu a=memory fs a)by(intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ _(conj Irb'2 Seg)))Cw)).
pose proof(Bounds bs 80 OB)as(BL&_&BU).
pose proof(Bounds ts 72 OT)as(TL&_&TU).
split.
2:{ intros base len addr O Cw;change(memory fu addr=memory u2 addr).
rewrite(Keep3 base len addr(or_introl O)Cw),(Keep2 base len addr(or_introl O)Cw).
apply Below1;destruct(Bounds base len O)as(_&_&HiB);unfold YD in Cw;lia. }
exists fu;split;[reflexivity|].
exists h3,old',(Yd7 dst a3::others),Src,bw,ow;split;[exact T3|split;[exact Eb|split]].
{ rewrite(Yf3Y fs fu stop owns bs ts arr old' _ _ bs 80 32 T2 OB ltac:(lia)Keep3).
rewrite(Yf3Y w1 fs top1 owns bs ts arr _ _ _ bs 80 32 T1 OB ltac:(lia)Keep2).
unfold Yl;rewrite K1;[exact Cb|rewrite Yq by(pose proof(w2n_lt h);lia);lia]. }
split;[exact Eo|split].
{ rewrite(Yf3Y fs fu stop owns bs ts arr old' _ _ ts 72 32 T2 OT ltac:(lia)Keep3).
rewrite(Yf3Y w1 fs top1 owns bs ts arr _ _ _ ts 72 32 T1 OT ltac:(lia)Keep2).
unfold Yl;rewrite K1;[exact Co|rewrite Yq by(pose proof(w2n_lt h);lia);lia]. }
split.
{ intros v Sv;destruct(SrcP v Sv)as((q&Iq&Aq&Bq) &Ne);split;[exists q;split;[right;exact Iq|split;[exact Aq|exact Bq]]|exact Ne]. }
split.
{ apply(owned_mono fu _ _ Q).
- intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
destruct Iq as[<-|Iq].
+exists(Yd7 dst a3);split;[left;reflexivity|split;[exact Aq|split;[exact Bq|exact Ready3]]].
+exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ys0 fs fu stop h3 q);[|exact G3|exact Dom3|exact Byte3|].
*apply(Ys0 w1 fs top1 stop q Rq Gs Dom2 Byte2).
intros c n a Seg Cw;exact(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q Iq)Seg)))Cw).
*intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror Iq))Seg)))Cw).
- rewrite<-Arb;change(Yhr fu(Yo(Yd7 rb new))(n2w 20*n2w 8)%w Q).
exact(Y50 fs fu stop(Yd7 rb new)_ Q Rrb2 Own2 Dom3 KeepRb). }
split.
{ destruct(T3)as(_&_&_&_&_&_&_&_&Grp3&_).
rewrite<-Aqt;apply(Yf3I x0 fu h3 qt Src).
- rewrite Aqt;exact Iv.
- exact(proj1(proj1 Grp3 qt ltac:(apply List.in_or_app;right;right;exact Iqt))).
- rewrite Dom3,Dom2,D1;reflexivity.
- intros c n a Seg Cw;exact(KeepAll qt c n a Iqt Seg Cw). }
intros r Ir Ar;unfold old' in Ir;apply List.in_app_or in Ir;destruct Ir as[Ir|[<-|Ir]].
- exfalso;destruct T3 as(_&_&_&_&_&_&_&_&_&ND3&_).
apply(Yf3i Yo pre(Yd7 rb new)post _ r ND3);[apply List.in_or_app;left;exact Ir|rewrite Ar;exact(eq_sym Arb)].
- exact(Y0i fs fu stop(Yd7 rb new)Rrb2 Lnk2 Dom3 Byte3 KeepRb).
- exfalso;destruct T3 as(_&_&_&_&_&_&_&_&_&ND3&_).
apply(Yf3i Yo pre(Yd7 rb new)post _ r ND3);[apply List.in_or_app;right;exact Ir|rewrite Ar;exact(eq_sym Arb)].
Qed.
End Qb9h.
Module Qb9i.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QZ QJ QbY Qab Qh5 Qaz QhN QN QT QaX QvP.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qbm Qaz QaT Qat QhN QJ Qef.
Import alignment.
Import Q2U.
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
Import QN QT QaQ QiF Qef QJ Qnj Qha QgV Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QrA Qvg QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwm Qb9b Qb9f Qb9c QZU Qvg QbX QFU.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Import Qb9g Qb9h Qpa Qsd.
Lemma load_word {F}(s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate.
cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s a)as[w];intros E;injection E as<-;exists w;reflexivity.
Qed.
  Definition storage_seed {F}(y:state 64 F)owns bs ts arr:=forall h old others bw ow,Yh7 y h owns bs ts arr old others ->Yl y bs 32=panSem.Word bw ->Yl y ts 32=panSem.Word ow ->exists Src:word 64->Prop,(forall v,Src v ->Y5v others v/\v<>ow) /\ Yhr y bw(n2w 20*n2w 8)%w(fun v=>YH6 y h others v/\~Src v/\v<>ow) /\ Yf36 y ow Src/\(forall r,List.In r old ->Yo r=bw ->YEv y r).
End Qb9i.
Module Qb9j.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ Qae QJ Qaf QQ QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qau Qbi Qbm Qaz QaL Qaa QaT Qat QhN QJ Qef.
Import alignment.
Import Qb6m Q2U QaJ.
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
Import QN QT QQ QaQ Qaa QiF Qef QJ Qaf Qnj QG Qha QgV Qae Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ QaL.
Import QaZ QrA Qau Qvg QZ4 QZI QaNF Qok Qkb QNJ Qb6n QpZ QbE QEH QO7 Qa0 Qag Qdf Qb6m Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwm Qb9b Qb9f Qb9c QZU Qvg QbX QFU.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Import Qb9g Qb9h Qpa Qsd.
Import Qb9i.
Theorem Yf3j {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:mapped initial ->reached QG.entry_call initial(Yy3 off)s ->List.In bspec(block_rows++[YaL]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->Yh7 s hp owns bs ts arr old others ->evaluate(Yy3 off,s)=(None,t) ->exists h pre dst post a,old=pre++dst::post/\Yan s bs off(Yo dst) /\w2n hp<=w2n h/\ Yh7 t h owns bs ts arr(pre++Yd7 dst a::post)others/\ (forall b n x,Yop owns(pre++post++others)b n ->YD b n x ->memory t x=memory s x) /\ memaddrs t=memaddrs s/\be t=be s.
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
exists h,pre,dst,post,a;split;[reflexivity|split;[exact(conj Dd Sd)|split;[lia|]]].
split;[|split;[exact Keep|split;[exact DomR|exact ByteR]]].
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
Lemma Yf3k {F}(s:state 64 F)b off v v':Yan s b off v ->Yan s b off v' ->v=v'.
Proof. intros(_&A)(_&B);rewrite A in B;injection B as ->;reflexivity. Qed.
Lemma Yf3l {F}(s:state 64 F)base specs items sp:List.Forall2(YaU s base)specs items ->List.In sp specs ->exists r,List.In r items/\YaU s base sp r.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros I;[destruct I|].
destruct I as[<-|I];[exists r;split;[left;reflexivity|exact R]|destruct(IH I)as(q&Iq&Rq);exists q;split;[right;exact Iq|exact Rq]].
Qed.
Lemma Yf3m {F}(s:state 64 F)base specs items:List.Forall2(YaU s base)specs items ->List.NoDup(map Yo items) ->forall sp1 sp2 a1 a2,List.In sp1 specs ->List.In sp2 specs ->record_offset sp1<>record_offset sp2 ->Yan s base(record_offset sp1)a1 ->Yan s base(record_offset sp2)a2 ->a1<>a2.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros ND sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E;[destruct I1|].
cbn[List.map]in ND;apply List.NoDup_cons_iff in ND as[Nin ND'].
destruct I1 as[<-|I1];destruct I2 as[<-|I2].
- exact(Ne eq_refl).
- destruct(Yf3l s base xs rs sp2 Rest I2)as(q&Iq& (Sq&_)).
pose proof(Yf3k s base _ _ _ S1(proj1 R))as X1;pose proof(Yf3k s base _ _ _ S2 Sq)as X2.
apply Nin;replace(Yo r)with(Yo q)by congruence;apply List.in_map;exact Iq.
- destruct(Yf3l s base xs rs sp1 Rest I1)as(q&Iq& (Sq&_)).
pose proof(Yf3k s base _ _ _ S2(proj1 R))as X1;pose proof(Yf3k s base _ _ _ S1 Sq)as X2.
apply Nin;replace(Yo r)with(Yo q)by congruence;apply List.in_map;exact Iq.
- exact(IH ND' sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E).
Qed.
  Definition YUV {F}(s:state 64 F)h(old others:list table_instance)(Src:word 64->Prop)bs ts bw ow:=Yl s bs 32=panSem.Word bw/\Yl s ts 32=panSem.Word ow/\ (forall v,Src v ->Y5v others v/\v<>ow) /\ Yhr s bw(n2w 20*n2w 8)%w(fun v=>YH6 s h others v/\~Src v/\v<>ow) /\ Yf36 s ow Src/\(forall r,List.In r old ->Yo r=bw ->YEv s r).
  Theorem Yf3n {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec Src bw ow:mapped initial ->reached QG.entry_call initial(Yy3 off)s ->List.In bspec(block_rows++[YaL]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->Yh7 s hp owns bs ts arr old others ->YUV s hp old others Src bs ts bw ow ->evaluate(Yy3 off,s)=(None,t) ->exists h old',w2n hp<=w2n h/\Yh7 t h owns bs ts arr old' others/\YUV t h old' others Src bs ts bw ow.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb&Co&SrcP&Own&Iv&Lnk)Run.
destruct(Yf3j initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
assert(NDold:List.NoDup(map Yo old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(Yf3l s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32&_& (S32&_)).
assert(A32:Yo r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:Yo dst<>bw).
{ apply(Yf3m s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto)); [rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(YZM s hp owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,YV q c n ->YD c n x ->memory t x=memory s x)by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yo qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++Yd7 dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(Yf3Y s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(Yf3Y s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(owned_mono t _ _(fun v=>YH6 s hp others v/\~Src v/\v<>ow)).
- intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(Ys0 s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite<-Arb;apply(Y50 s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_&_&_&_&_&_&_&_&Grp2&_).
rewrite<-Aqt;apply(Yf3I s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(Y0i s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite<-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(Y0i s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.
  Import QaxA Qyg Qe6 Qfg.
  Lemma Yf3o {F}(s:state 64 F)hp r sources:Ybl s hp r ->YYY s r sources ->Yf36 s(Yo r)(YgF sources).
Proof.
intros(Base&W&Wide&Rep)Values.
destruct Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as(_&_&_&_&_&_&_&_&Ns&Count&Ord).
exists pos,(array_order(table_arrays_at r)),(array_nodes(table_arrays_at r));split;[exact Count|split;[exact Ord|split;[exact Ns|]]].
intros j I.
destruct(memory s(Yf8(array_order(table_arrays_at r))j))as[i]eqn:Oi.
destruct(memory s(Yb6(array_nodes(table_arrays_at r))i(n2w 8)))as[v]eqn:Vi.
exists i,v;split;[reflexivity|split;[exact Vi|]].
exact(Values j pos i v Count I Oi Vi).
Qed.
  End Qb9j.
Module Qb9k.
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
Import QeO Qb9Z Qb90 Qbm QZ QT QU Qrz Qb9a QJ2 Qwr QQ Qbi Qab QcF Qs2 Qb8x Qbh QaJ QaR QN Qau Qat Qb9j QaT Qae QbE Qa0 Qfu QcU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yf3p {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 row name key:Y7 s bs tx msg fence first owns ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->List.In(record_offset row) [8;24;40;56] ->Yn s hp0 ->Yf30 s t tx hp0.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybl en hp item).
{ pose proof(YlZ s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Ydo s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YY2 off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybv s tx tx_rows fresh spec Tx InSpec)as(preR&q&postR&PartsR& (Sq&_)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Yba s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YOZ _ _ ND))as Dist.
assert(Ne:Yo item<>Yo q).
{ rewrite map_app in Dist.
refine(Yf3m s tx _ _ Tx(proj2(YOZ _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite<-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Ylk en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(YfV _ _)Peer b len Seg)Cell).
Qed.
Theorem Yf3q {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 ret:Y7 s bs tx msg fence first owns ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yn s hp0 ->Yf30 s t tx hp0.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybl en hp item).
{ pose proof(YlZ s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Ydo s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YY2 off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybv s tx tx_rows fresh spec Tx InSpec)as(preR&q&postR&PartsR& (Sq&_)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Yba s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YOZ _ _ ND))as Dist.
assert(Ne:Yo item<>Yo q).
{ apply(Yf16 old fresh item q Dist);[rewrite Parts;apply in_elt|exact Iq]. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Ylk en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(YfV _ _)Peer b len Seg)Cell).
Qed.
Lemma Yf3r {F}(s:state 64 F)tx hp h off r old fresh warm owns:List.Forall2(YaU s tx)tx_rows fresh ->Ydn s hp owns((old++fresh)++warm) ->List.In off[16;32;48;64] ->Yl s tx off=Word(Yo r) ->YaT s h r ->List.In r((old++fresh)++warm).
Proof.
intros Tx G I Slot Tr.
destruct(YY2 off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybv s tx tx_rows fresh spec Tx InSpec)as(pre&q&post&Parts& (Sq&_)).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
assert(q=r)by(apply(Yba s hp h q r(proj1(proj1 G q Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
now subst q.
Qed.
  Lemma Yf3s {F}(s u t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yf30 s u tx hp ->memaddrs u=memaddrs s ->be u=be s -> (forall off,List.In off[16;32;48;64] ->Yl u tx off=Yl s tx off) ->Yak u bs pl rows n bo arr tx log builder msg fence first ->Yn u stop ->Yf30 u t tx stop ->Yf30 s t tx hp.
Proof.
intros Past D B Slots(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_)Ptr Step off r I Slot Tr b len a Seg Cell.
pose proof(Ydo u stop h Ptr H)as Eq;subst h.
pose proof(Past off r I Slot Tr)as Keep.
pose proof(Yfc s u hp r Tr D B Keep)as Mid.
assert(Su:Yl u tx off=Word(Yo r))by(now rewrite Slots).
pose proof(Yf3r u tx stop hp off r old fresh warm _ Tx G I Su Mid)as Im.
rewrite(Step off r I Su(conj(proj1(proj1 G r Im))(proj2 Mid))b len a Seg Cell).
exact(Keep b len a Seg Cell).
Qed.
Lemma Yf3t {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yf30 s t tx hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_)Ptr Keep off r I Slot Tr b len a Seg Cell.
pose proof(Ydo s hp h Ptr H)as Eq;subst h.
pose proof(Yf3r s tx hp hp off r old fresh warm _ Tx G I Slot Tr)as Im.
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp _ r b len G Im Seg)as Low.
destruct(proj1 Tr)as(Base&_&Str&Rep).
pose proof(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YD in Cell;apply Keep;lia.
Qed.
End Qb9k.
Module Qb9l.
Import Qb8q.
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
Import Qb9Y Qb9k QA1 Qb9Z Qb5 Qas QZ Qwr Qvo Qaa QaE QnT QQ Qwm QnJ QN Qau QfA Qae QdB Qad QaD QeR QDW Qat QaJ QQy Qbh QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yf3u {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64)L(r:table_instance):= (exists hp old fresh warm,Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ Yv0 s bs pl rows n bo arr tx log builder msg fence first L/\List.In r(L++(old++fresh)++warm)).
Definition Yf3v {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64)L(a:word 64):=YD bs 80 a \/YD tx 72 a \/YD msg 176 a \/YD log YP a \/exists r b len,Yf3u s bs pl rows n bo arr tx log builder msg fence first L r/\YV r b len/\YD b len a.
Section StorageFrame.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(L:list table_instance).
Hypothesis H:Yn s hp.
Hypothesis Pt:Yn t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Yf3v s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a.
Lemma Yf3w r b len a:Yf3u s bs pl rows n bo arr tx log builder msg fence first L r ->YV r b len ->YD b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem Yf3x:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yv0 s bs pl rows n bo arr tx log builder msg fence first L ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ Yv0 t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq&old&fresh&warm&Lay)Ext.
pose proof Lay as(Hq&_).
pose proof(Ydo s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Layt:Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r&b&len&I&Sg&C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(Yf3w r b len a);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:Ydn t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(Yf3w r b len x);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydo t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yz4 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yz4 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yz4 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End StorageFrame.
Definition Yf3y:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag true;Yag false;journal_key;strlit "journal";strlit "journal_cap"].
  Theorem Yf3z {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp top:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->G s ->R s ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k Yf3y ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) -> (forall a,Yf6 pl bo a ->memory t a=memory s a) -> (forall a,Yf3v s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a) -> ((forall a,Yf0k head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros builder G R M(Pair& (Warm&Fields) &Early)Rows After O BA Low Ptr Pt Al Span Names D B Slab Initial Keep.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(h&old&fresh&warm&Lay).
pose proof(Ydo s hp h Ptr(proj1 Lay))as E;subst h.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_&_&_&Tx&_&Group&_).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;now left).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;now left).
split.
- intros LowKeep;split.
+refine(Yf2y s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm M Pair Lay Pt Al Span BG TG _ _ D B Low ltac:(lia)ltac:(lia)Slab _).
*apply Names;cbn;tauto.
*intros[];apply Names;cbn;tauto.
*intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply Keep;[now left|right;now left|right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror I)))).
+pose proof(w2n_lt hp);split.
*split.
-- apply(Ysb s t msg ltac:(lia));[intros a C;apply Keep;right;right;now left|exact Warm].
-- apply(Yic s t tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply Keep;right;left;unfold YD;rewrite Yq by lia;lia.
*intros a E;rewrite<-(Early a E).
destruct E as[Old|New];[exact(Initial a Old)|exact(LowKeep a(or_intror New)(proj1 New))].
- destruct(Yf3x s t bs pl rows n bo arr tx log builder msg fence first hp top L Ptr Pt Al Span D B Keep BG TG RM Ext)as((ht&old' &fresh' &warm' &New) &Et).
pose proof(Ydo t top ht Pt(proj1 New))as E;subst ht.
refine(Yf31 s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp top old fresh warm old' fresh' warm' L Rows Lay New(proj1 Span)After D B _ _ _ Et _ _).
+intros k I;apply Names;cbn in I|-*;tauto.
+intros a C;apply Keep;right;now left.
+intros a C;apply Keep;right;right;right;now left.
+intros off r I Slot Tr b len a Seg C.
pose proof(Yf3r s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
+intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qb9l.
Module Qb9m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QbK Qaq Qac.
Import Qaj Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ Qw1.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN QQ SiteTracker QJ Qaq QiN QaE Qbe QbX Qbf Qaj QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker Qac.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA Qaj QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QZD Qb07 Qb06 QBm QTo QQy Qat Qwr QaE QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QbK Qaq Qac.
Import RunInvCont.
Import SiteEm QiZ Qw1 PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qb05 Qdx Qbf QbK QQ QaE Qby ProtectedGlobal Qwr.
Import Qb12 Qb13 FirstDirectRows QcK QSu QKg.
Import QBm QTo Qb06.
Local Opaque Yi guestAst evaluate.
Definition gallow(l:list string.string):=fun g=>existsb(fun h=>bool_decide(g=h))(List.map strlit l).
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
  Definition within {F}(p:prog 64)(e:state 64 F)(Q:funname ->state 64 F ->prog 64 ->state 64 F ->Prop):=forall s0 site0 g a0 p0 ls0 rt0,reached p e site0 s0 ->YJ site0 g a0 ->QJ.entry_call s0 g a0 p0 ls0 rt0 ->Q g s0 p0(set_locals ls0(dec_clock s0)).
Section GetAccount.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
      Theorem reader_invocation root(start:state 64 F)site f args:mapped start ->arithmetic_reader 8 f=true ->YcR root start P site f args.
Proof.
intros Ms Hf s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(reader_entry s t f args p ls rt r(proj1 M)Hf En Run)as(Mz&Gz&Dz&Bz&_).
apply(YecF bs pl rows n bo arr tx floor log kbuf address builder msg fence first Before After s t);[|exact Dz|exact Bz|exact Live].
unfold Yx;rewrite Mz,Gz;reflexivity.
Qed.
  Ltac gpick Ag:=unfold gallow in Ag;simpl in Ag;repeat(apply orb_true_iff in Ag as[Ag|Ag];[apply bool_decide_spec in Ag;subst|]);try(apply bool_decide_spec in Ag;subst);try discriminate Ag.
    End GetAccount.
End Qb9m.
Module Qb9n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QU QiN QaE Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QZD Qb07 Qb06 QBm QTo QQy Qat Qwr QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qb05 Qdx QaE Qby ProtectedGlobal Qwr.
Import FirstDirectRows QcK QSu QKg.
Import QBm QTo Qb06 Qb9m Qb12 Qb13.
Local Opaque Yi guestAst evaluate.
Section SetCode.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
    Definition copy_entry(e:state 64 F):=exists dst size,Ya e(strlit "dst")dst/\Ya e(strlit "n")(n2w size) /\ size+32<dimword 64/\w2n dst+size<=dimword 64/\ forall a,YeaS e bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n dst \/w2n dst+size<=w2n a.
    End SetCode.
End Qb9n.
Module Qb9o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QS1 QTA QTc QaQ QT9 QTH QTu QTn QaT QUe QDW QO7 Qve QUx QUy QjJ QCJ QRY QZD Qb07 Qb06 QBm QTo QQy Qat Qwr QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qb05 Qbf QaE Qby ProtectedGlobal Qwr.
Import FirstDirectRows QcK QSu QKg.
Import QBm QTo Qb06 Qb13 Qb9m Qb9n Qb12 Qdx Qqb.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
Section Destroy.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  End Destroy.
End Qb9o.
Module Qb9p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QjJ QCJ SiteTracker.
Import Qab Qat QQy QiN QRo QQ4.
Import QJ2 QDW Qve QO7 QaQ QPU QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QRw QZD QS1 QTA QwW QSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QKg Qb05 Qdx Qbf QaE Qby ProtectedGlobal Qwr.
Import Qb14 Qb9m Qb9n Qb12 Qb9o QSu QcK Qb07 Qb06 QTo QBm Qb13.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
Section DestroyStorage.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
        End DestroyStorage.
End Qb9p.
Module Qb9q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QU QiN QaE Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QjJ QCJ SiteTracker QBA.
Import Qab Qat QQy QiN QRo QQ4.
Import QJ2 QDW Qve QO7 QaQ QPU QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QRw QZD QS1 QTA QwW QSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QKg Qb05 Qdx Qbf QaE Qby ProtectedGlobal Qwr.
Import Qb15 Qb9p Qb14 Qb9m Qb9n Qb12 Qb9o QSu QcK Qb07 Qb06 QTo QBm Qb13 Qay2.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
Section DestroyStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
  Definition Yf40(e:state 64 F):=exists addr,Ya e(strlit "t")address/\Ya e(strlit "key")addr/\ (forall hp outer rws,YnR e tx hp log kbuf outer rws ->w2n tx+72<=w2n(Yo outer) /\YCJ(Yh guestFn_jdel)e log).
End DestroyStorage3.
End Qb9q.
Module Qb9r.
Import Base.
Import words alignment.
Import panSem.
Import QeR QaD QbO Qaz QpN Q8c Qa9 Qat.
Open Scope N_scope.
Theorem Yf41 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm) ->Yaw r<=64 ->let a:=table_arrays_at r in YpU(Yo r)hp(array_keys a)(array_nodes a)(array_order a) (Yde a)(table_stride r)(YE bs)(Yaw r).
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_&Bounds)Member Width.
assert(Buf:YS bs pl rows n bo arr tx log builder fence first(YE bs)64).
{ left;left;unfold YbE;right;right;right;left;left;left;split;reflexivity. }
apply(Yecq hp r(YE bs)8).
- apply aligned_align.
- exact Width.
- exact(proj2(proj2(Bounds _ _ Buf))).
- intros b len c k(-> & ->)Seg;exact(proj2(proj1 Group r Member)_ _ c k Buf Seg).
Qed.
End Qb9r.
Module Qb9s.
Import Base.
Import words.
Import panSem.
Import QTo QJ2 QaJ QeR QaD Qau Qat Qae QbO Qaz QcU.
Open Scope N_scope.
Theorem Yf42 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log<=w2n tx ->YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a.
Proof.
intros buf(hp&old&fresh&warm&Layout)BsBuf Log Tx Fp.
change(Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&_&TxEnd&Fence&_&_&_&_&_&_&_&Group&_).
assert(Buf:YS bs pl rows n bo arr tx log builder fence first buf 64).
{ left;left;unfold YbE;right;right;right;left;left;left;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YD in*;try lia.
assert(Away:YU buf 64 b len);[|unfold YU in Away;lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- destruct(Ext h os fs ws Lay)as(G&_);exact(proj2(proj1 G r I)buf 64 b len Buf Seg).
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y8i s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)buf 64 b len Buf Seg).
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yo r) /\YaT s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Import string.
Import mlstring.
Import Qb9n QT.
Import finite_map.
Import panProps.
Import Ast.
End Qb9s.
Module Qb9t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QjJ QCJ SiteTracker.
Import Qab Qat QQy QiN QRo QQ4.
Import QJ2 QDW Qve QO7 QaQ QPU QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QRw QZD QS1 QTA QwW QSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QKg Qb05 Qdx Qbf QaE Qby ProtectedGlobal Qwr.
Import Qb9q Qb15 Qb9p Qb14 Qb9m Qb9n Qb12 Qb9o QSu QcK Qb07 Qb06 QTo QBm Qb13.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
    Section DestroyStorage4.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.
    End DestroyStorage4.
End Qb9t.
Module Qb9u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QjJ QCJ SiteTracker.
Import Qab Qat QcU QQy QiN QRo QQ4.
Import QJ2 QDW Qve QO7 QaQ QPU QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QRw QZD QS1 QTA QwW QSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal Qae.
Import QZ.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QKg Qb05 Qdx Qbf QaE Qby ProtectedGlobal Qwr.
Import Qb9q Qb15 Qb9p Qb14 Qb9m Qb9n Qb12 Qb9o QSu QcK Qb07 Qb06 QTo QBm Qb13 Qb9t Qb16.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
Lemma marks_frame {F}(x y:state 64 F)tx:memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->YecL x tx ->YecL y tx.
Proof.
intros Mm Gg Dd Bb Mr h H;unfold Yn in H;rewrite Gg in H;destruct(Mr h H)as(r&S&Tr);exists r;split.
- unfold Yl in*;rewrite Mm;exact S.
- exact(Yh6 x y h r Mm Dd Bb Tr).
Qed.
      Section MarksPaths.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\YecL x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.
  End MarksPaths.
End Qb9u.
Module Qb9v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QjJ QCJ SiteTracker.
Import Qab Qat QQy QiN QRo QQ4.
Import QJ2 QDW Qve QO7 QaQ QPU QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QRw QZD QS1 QTA QwW QSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QKg Qb05 Qdx QaE Qby ProtectedGlobal Qwr.
Import Qb9q Qb15 Qb9p Qb14 Qb9m Qb9n Qb12 Qb9o QSu QcK Qb07 Qb06 QTo QBm Qb13 Qb9t Qb9u Qb16 Qjy.
Local Opaque Yi guestAst evaluate.
Definition Yf43:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set") [panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 24)]);Var Local(strlit "k");Const(n2w 1)].
Definition Yf44:=gallow["node_new_branch";"scratch_alloc";"node_new_leaf";"compact_to_nibbles";"node_new_hashed";"node_new_ext";"_resolve_step";"_decode_step";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_header";"_decode_witness_node_body";"rlp_item_total_unchecked";"rlp_list_to_slices";"scratch_release";
"_decode_witness_node_mpt";"scratch_mark";"rlp_item_total";"htab_grow";"rlp_list_count";"rlp_read_length";"keccak_f1600";"_decode_witness_node";"mpt_fail";
"nodedb_lookup";"decode_account_from_leaf";"ws_account_leaf";"ws_get_account_optional";"decode_witness_to_mpt";"trap_with";"keccak_absorb_block";"memzero";
"trie_walk";"key_to_nibbles";"rlp_fail";"rlp_item";"bswap64";"htab_new_node";"memcpy";"htab_new_internal";"htab_first_diff";"htab_new_leaf";"htab_find_leaf";
"htab_get";"u256_from_be";"rlp_decode_fully";"heap_release";"trie_lookup";"keccak256";"alloc";"heap_mark";"ws_storage_trie";"memeq";"ws_storage_root_of";
"ws_get_storage";"record_pre_state_read";"stor_lookup";"htab_set";"sk_make";"get_storage"].
Local Transparent Ypj.
Local Opaque Ypj.
  Section GetStorage2.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\YecL x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.
  End GetStorage2.
End Qb9v.
Module Qb9w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QiN QaE Qbe QbX Qbf QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe Qbf QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas QaE.
Open Scope N_scope.
Import Qbe QC5.
Import QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT QjJ QCJ SiteTracker.
Import Qab Qat QQy QiN QRo QQ4.
Import QJ2 QDW Qve QO7 QaQ QPU QTc QQ9 QSH QS5 QTj QQq QRY QTn QTu QSp QTz QTH QNo QS0 QRw QZD QS1 QTA QwW QSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qbf Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QKg Qb05 Qdx Qbf QaE Qby ProtectedGlobal Qwr.
Import Qb9q Qb15 Qb9p Qb14 Qb9m Qb9n Qb12 Qb9o QSu QcK Qb07 Qb06 QTo QBm Qb13 Qb9t Qb9v Qko Qb9u Qb16 Qjy.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only Yfm Ypj.
  Section SkMake3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\YecM x bs tx msg.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.
End SkMake3.
Section GetStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>Ysf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\YecM x bs tx msg.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.
  End GetStorage3.
End Qb9w.
Module Qb9x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QL5 QLM QLX QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QOM QiF Qnj Qha Qkb QiP QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo QAS QPh.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QJk QnC.
Import QN SiteTracker QJ QaJ QiN Qbe QbX QjJ Qkm Qe0 QC5 Qqb.
Import alignment.
Import QaQ Qwr Qqf Qbe QJk.
Import QFl QKZ QKm QD2 Qmz Qap QpM QME QCJ QN FirstDirectRows Qhl QaT Qas.
Open Scope N_scope.
Import Qbe QC5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qas Qhl.
Import QRT SiteTracker.
Import Qab.
Import QRo QQ4 QSM QJ2 QPU.
Import QQ9 QSH QS5 QTj QQq QSp QTz QNo QS0 QRw QiN QTA QTc QaQ QT9 QTH QTu QTn QaT QDW QO7 Qve QUx QUy QjJ QCJ QRY Qb07 Qb06 QQy Qbh Qwr QaJ Qb08 Qb15 QUe QZD QTo QBm Qat Qb16 Qko Qb9w QS1.
Local Opaque Yi guestAst evaluate.
  Lemma Yf45 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len:Yn s hp ->live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->YV r b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros H Lr Sg.
assert(Rd:Ybl s hp r).
{ destruct Lr as[(hp' &o' &f' &w' &L' &Lay' &Ie&I)|[(hp' &off&H' &Io&Gc&Tr)|(hp' &outer&rws&Dir&Ir)]].
- pose proof Lay' as(H'' &_);pose proof(Ydo s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' &_);exact(proj1(proj1 Gr' r I)).
- pose proof(Ydo s hp hp' H H')as Eq;subst hp';exact(proj1 Tr).
- pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Ydo s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO&_&Rows&_).
destruct Ir as[->|I];[exact(proj1 TrO)|exact(proj1(proj1(Rows r I)))]. }
destruct Rd as(Bq&Wq&Wide&Rep);exact(YcE s hp _ _ _ _ Rep Bq Wide b len Sg).
Qed.
    End Qb9x.
Module Qb9y.
Import Qau Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QdC ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah Qfq Qbm Qcq QeZ QaT QG Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdn Qac QhI Qan Qag QbY Qab Qaz Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import QeO Qdq Qc1 Qc7.
Import alignment.
Import Qfu QasN QasM QasR Q6S QasS QasT Qael Qef Qkl QQ Qs2 QdC QeQ QG Qab QbX QaQ Qn1 QgV QAl.
Local Abbreviation body:=Ycy.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QasV QkH Qjp.
Local Example suffix_keeps_nibble:keeps_key YaF YsS body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yf46 input ctxt s0 k sys s t rv nib cap a lower regions:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n YG<=w2n a ->w2n nib+64<=w2n a -> (exists b n,regions b n/\YD b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->YFT s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdJJ body s(Yjx a(memory s a))Ye5V 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(Yxt _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Ye5V in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye5U s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yqf YbkB body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ylk en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YfV _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye5D start s en z cap a lower val M Base Root U P(YXh _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(Ye5C en z nib a val(YN _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye5M start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye5A start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye5B start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End Qb9y.
Module Qb9z.
Import Qb8q.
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
Import Q1J QA1 Qb9l Qas Qci QT Qag Qaw QTo Qat Qb9x Qb9a Qan Qvo Qaa Qah QaE QhB QQ Qc1 Qac Qai Q6S Qaq QJ Qcw QY QN Qau QG QarI Qb9y QasV QfA Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ydzt.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycy)Yf3y=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yf47 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L b len:= ((b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=log/\len=YP) \/exists r,Yf3u s bs pl rows n bo arr tx log builder msg fence first L r/\YV r b len) \/ (b=log/\len=w2n fence-w2n log) \/ (b=pl/\len=64) \/ (b=bo/\len=72).
Theorem Yf48 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf47 s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YFT s X ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> ((forall a,Yf0k head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time.
pose proof Rs as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yaa _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yie Ycy s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k Yf3y ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Ycy,s)(proj1 Ms)AtKey _ _ Run). }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=YP)by reflexivity|| (vm_compute;discriminate).
assert(W:forall b len a,X b len ->YD b len a ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf46 input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
refine(Yf3z head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp top Ms Gs Rs After O BA DirLow H P Al' Span Names D Byte _ _ _).
- intros a A E;apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold YD;lia|lia|lia|lia|lia].
- assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(Yf0T s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs))H(bo+n2w 64)%w ltac:(unfold Yf6;cbn[List.In];tauto))as B.
rewrite Yq in B by(pose proof(w2n_lt arr);lia);lia. }
pose proof(w2n_lt hp);intros a[<-|[<-|[<-|[<-|[]]]]].
all:first[apply(W pl 64 _);[right;right;left;auto|unfold YD;rewrite Yq by lia;lia|lia|lia|lia|rewrite Yq by lia;lia] |apply(W bo 72 _);[right;right;right;auto|unfold YD;rewrite Yq by lia;lia|lia|lia|lia|rewrite Yq by lia;lia]].
- intros a I.
assert(Fp:YeaS s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r&b&len&Rw&Sg&C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(Yf34 s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]].
+apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W log YP a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+destruct(Yf45 s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb&Sz&Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
Qed.
Definition YLF(pl b:word 64) (len:N):=b=n2w 88/\len=w2n pl-88.
Theorem Yf49 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf47 s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->FLOOKUP(globals head)YaF=Some(ValWord nib) ->YFT s(YLF pl) ->YFT s X ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t/\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound HeadNib Prefix Cache Run Time.
destruct(Yf48 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(Next&Rows).
split;[apply Next|exact Rows].
intros a A Low.
destruct A as[Old|(_&_&Sfront&_&Gap)].
- pose proof(w2n_lt arr);destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Low by lia;lia.
- pose proof Rs as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
apply(Yf46 input ctxt s0 k sys s t ret nib hp a lower(YLF pl)Decl Sys At U Pair H Limit Nib Sfront(Gap nib HeadNib));[|exact Prefix|exact Run|exact Time].
exists(n2w 88:word 64),(w2n pl-88);split;[split;reflexivity|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n a)in Sfront;lia.
Qed.
End Qb9z.
Module QbA0.
Import Base Classical.
Import words.
Import Qb9z Qat.
Open Scope N_scope.
  Lemma YCX(pl bs msg:word 64)item:88<=w2n pl ->w2n pl<=w2n msg+176 -> (forall c k,YV item c k -> (w2n pl+64<=w2n c/\ w2n c+k<=w2n bs) \/w2n msg+176<=w2n c) ->Yau(YLF pl)item.
Proof.
intros Low High Loc b n c k[-> ->]In.
destruct(Loc c k In)as[[L _]|L];left;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbA0.
Module QbA1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qrz.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE QDU Qbh Qa9 Qaj4 Qul Qbi Qgo Qbm QUw QajT.
Theorem Yf4A {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Ready:Ybl en hp item).
{ pose proof(YlZ s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YOh en fin hp item key(n2w 1)rv Ready Ptr Lim Me T K V Body)as High.
intros a Big;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End QbA1.
