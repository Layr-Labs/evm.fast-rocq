From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0003 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0011 ProofBatch0009 ProofBatch0006 ProofBatch0004 ProofBatch0001 ProofBatch0037 ProofBatch0014 ProofBatch0022 ProofBatch0025 ProofBatch0024 ProofBatch0008 ProofBatch0010 ProofBatch0028 ProofBatch0034 ProofBatch0018 ProofBatch0026 ProofBatch0015 ProofBatch0023 ProofBatch0036 ProofBatch0030 ProofBatch0016 ProofBatch0033 ProofBatch0035 ProofBatch0029 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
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
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.list.src Require list.

Module QcBP.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QbMP Qvx.
Import QbV3 QZa QHa.
Theorem YlgJ {F} (s t:state 64 F)tab nodes ni nl n p:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(YcBY,s)=(None,t) ->locals t=locals s /\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(firstn 7(YOz tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)(firstn 7 Yas9) ->exists dest w,eval u a=Some(ValWord dest) /\Ya u k w /\List.In(dest,w)(firstn 7(YOz tab nodes ni nl n p))).
{
intros u a k Loc In;unfold Yas9 in In;cbn[firstn List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply YBj;apply B;eassumption|apply Ybc;apply B;exact T]|split;[apply B;eassumption|unfold YOz;cbn[firstn List.In];tauto]].
}
destruct(YdU6 _ _ reflected_prefix_writes s t _ _ Facts Run)as(Mem & Loc);auto.
Qed.
Lemma YlgI {F} (s u:state 64 F)tab nodes order cap ni nl n p:
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->p<>ni ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YcBY,s)=(None,u) ->
locals u=locals s /\ (forall off,off=8 \/off=16 ->memory u(YbJ nodes p(n2w off))=memory s(YbJ nodes p(n2w off))) /\
Yj u tab 56=Yj s tab 56.
Proof.
intros(Hdr & Room & Lim)BI BL BN BP Diff T Ns I L N P Run;destruct(YlgJ _ _ _ _ _ _ _ _ T Ns I L N P Run)as(Loc & Mem).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
split;[exact Loc|split].
- intros off O;destruct(Mem(YbJ nodes p(n2w off)))as[Same|(w & V & In)];[exact Same|exfalso].
unfold YOz in In;cbn[firstn List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:match type of Eq with YbJ _ ?j(n2w ?k)=_=>destruct(YagN nodes order cap j p k off Room ltac:(assumption)BP ltac:(reflexivity)ltac:(lia)Eq);intuition congruence end.
- destruct(Mem(tab+n2w 56)%w)as[Same|(w & V & In)];[exact Same|exfalso].
unfold YOz in In;cbn[firstn List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:match type of Eq with YbJ _ ?j ?k=_=>apply(Yyl tab nodes cap j k 56 Sep ltac:(assumption)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact Eq end.
Qed.
End QcBP.

Module QcpE.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import Qhj QaP.
Import Q2V QbV3 QbIP QgP QcBP.
Definition YasE(left old:word 64):N:=if decide(left=old)then 8 else 16.

Lemma Ykj8 {F} (s t:state 64 F)nodes ni n p left ret:
p<>n2w 0 ->Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ykm s nodes p 8 left ->
evaluate(YaDc,s)=(Some(panSem.Return ret),t) ->
forall cell,memory t cell=YaFn(YbJ nodes p(n2w(YasE left n)))ni(memory s)cell.
Proof.
intros NZ Nodes I N P[L D]Run cell.
change(evaluate(Seq(site[left_seq]YaDc) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ydl _ _ _ _ _(YK8(fun _=>false) (fun _=>False)ltac:(intros;discriminate) (site[left_seq]YaDc)eq_refl)Run)as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _ <-|discriminate Done].
change(evaluate(If(Cmp Equal(Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site[left_seq]YaDc with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u))in Write.
rewrite evaluate_eqn in Write;cbn[evaluate_body eval]in Write;rewrite P in Write;cbn[ValWord word_cmp]in Write.
assert(E:bool_decide(p=n2w 0)=false)by(unfold bool_decide;destruct(decide _);congruence);rewrite E in Write.
change(evaluate(If(Cmp Equal(panLang.Load One(YGC(strlit "p")(n2w 8)))(Var Local(strlit "n")))
(Store(YGC(strlit "p")(n2w 8))(Var Local(strlit "ni")))
(Store(YGC(strlit "p")(n2w 16))(Var Local(strlit "ni"))),s)=(None,u))in Write.
rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
pose proof(Yar9 s nodes p 8 _ left Nodes P L D)as Read.
cbn[eval]in Write;cbn[eval]in Read;rewrite Read,N in Write;cbn[ValWord word_cmp]in Write.
unfold YasE;unfold bool_decide in Write;destruct(decide(left=n)).
all:match goal with |-context[YbJ _ _(n2w ?off)] =>
let A:=constr:(YBj s(strlit "p")nodes p(n2w off)Nodes P)in
destruct(YbE s u _(Var Local(strlit "ni"))_ _ A I Write)as(_ & Hit & Miss)end.
- unfold YaFn;destruct(decide(cell=YbJ nodes p(n2w 8)))as[At|Away];[rewrite At;exact Hit|apply Miss;exact Away].
- unfold YaFn;destruct(decide(cell=YbJ nodes p(n2w 16)))as[At|Away];[rewrite At;exact Hit|apply Miss;exact Away].
Qed.
End QcpE.

Module Qdik.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import Qhj QaP.
Import Q2V QbV3 QbIP QgP QcBP.
Import QcpE QHa.
Theorem YkQH {F} (s t:state 64 F)tab nodes order cap ni nl n p left ret:
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
p<>ni ->p<>n2w 0 ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
Ykm s nodes p 8 left ->evaluate(YYw,s)=(Some(panSem.Return ret),t) ->
Yj t tab 56=Yj s tab 56 /\
(forall off,off=8 \/off=16 ->
memory t(YbJ nodes p(n2w off))=
if decide(off=YasE left n)then Word ni else memory s(YbJ nodes p(n2w off))).
Proof.
intros Range BI BL BN BP Fresh NZ T Ns I L N P[Link Domain]Run.
destruct(YhI8 _ _ _ Run)as(u & Prep & Pub).
destruct(YlgI _ _ _ _ _ _ _ _ _ _ Range BI BL BN BP Fresh T Ns I L N P Prep)as(Loc & Fields & Root).
assert(B:forall key w,Ya s key w->Ya u key w)by(unfold Ya;intros;rewrite Loc;assumption).
assert(V:Ykm u nodes p 8 left).
{ split;[unfold Yfa;rewrite Fields;auto|rewrite(proj1(evaluate_invariants _ _ _ _ Prep));exact Domain]. }
pose proof(Ykj8 _ _ _ _ _ _ _ _ NZ(B _ _ Ns)(B _ _ I)(B _ _ N)(B _ _ P)V Pub)as Update.
destruct Range as(Hdr & Room & Lim).
assert(Off:YasE left n<32)by(unfold YasE;destruct(decide _);reflexivity).
assert(Small:w2n(n2w(YasE left n):word 64)=YasE left n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(YasE left n<18446744073709551616);lia]).
split.
- unfold Yj in *;rewrite Update;unfold YaFn;destruct(decide _)as[Eq|];[|exact Root].
exfalso;apply(Yyl tab nodes cap p(n2w(YasE left n))56);[unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact BP|lia|reflexivity|exact Eq].
- intros off O;rewrite Update;unfold YaFn.
destruct(decide(off=YasE left n))as[->|Diff].
+ destruct(decide _);congruence.
+ destruct(decide _)as[Eq|];[|apply Fields;exact O].
exfalso;apply Diff;exact(proj2(YagN nodes order cap p p off(YasE left n)Room BP BP ltac:(lia)Off Eq)).
Qed.
End Qdik.

Module QcpF.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Qja Q1D.
Import Qhj QaP.
Import Q2V QbV3 QbIP QgP QcBP.
Import QcpE QHa.
Import Qdik.
Theorem YeBo {F} (s t:state 64 F)tab nodes order cap ni nl n p left ret:
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
p<>ni ->p<>n2w 0 ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
Ykm s nodes p 8 left ->evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
Yj t tab 56=Yj s tab 56 /\
(forall off,off=8 \/off=16 ->
memory t(YbJ nodes p(n2w off))=
if decide(off=YasE left n)then Word ni else memory s(YbJ nodes p(n2w off))).
Proof.
intros Range BI BL BN BP Fresh NZ T Read I L N P Field Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(YeB 40))YYw,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
exact(YkQH mid t tab nodes order cap ni nl n p left ret Range BI BL BN BP Fresh NZ
ltac:(apply Yav;[discriminate|exact T])ltac:(apply YaS)
ltac:(apply Yav;[discriminate|exact I])ltac:(apply Yav;[discriminate|exact L])
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Field Run).
Qed.
End QcpF.

Module Q5B.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import Q1h QJ1 QYM QYB QcpF.
Theorem YcRO {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
Yzb s tab ni size stride keys nodes order count cap ->Yaj s tab 56 root ->
YIN s nodes root bits cap live tag ->(forall i,live i ->i<>n2w 0) ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
Ykm s nodes ni 24 d ->Ykm s nodes nl 24 bits ->w2n(YjY s nodes nl 16)<=cap ->
memaddrs s(YbJ nodes ni(n2w 8)) ->memaddrs s(YbJ nodes ni(n2w 16)) ->
(forall j,w2n j<w2n count ->exists i,memory s(Ye8 order j)=Word i /\(live i \/i=nl)) ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
YFk t tab nodes order(Yr2 p ni root)(n2w size)count cap(YkM live ni nl)(Ymu tag ni nl d bits).
Proof.
intros bits(Layout & BI & Count & _ & _ & _ & Len & _ & Ns0 & Ns & C & O)Root Tree NZ BL Dist IZ LZ Fresh Free Sub Par Strict TI TL Ord D8 D16 Entries T I L N P Run.
pose proof Tree as(Ordered & Top & Bounds & _);pose proof(Bounds n Sub)as BN.
assert(Cases:(p=n2w 0 /\n=root) \/(live p /\w2n(tag p)<w2n d))by(destruct Par as[X|(V & Cut & _)];auto).
assert(BP:w2n p<=cap)by(destruct Cases as[(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Cases as[(-> & _)|(V & _)];[exact IZ|intro E;apply Fresh;rewrite E;exact V]).
assert(LP:nl<>p)by(destruct Cases as[(-> & _)|(V & _)];[exact LZ|intro E;apply Free;rewrite E;exact V]).
pose proof(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
pose proof(YiVp s t tab nodes order root cap ni nl n p d bits live tag ret Layout BI BL BP Dist NP LP Fresh Free Sub
ltac:(intro Z;destruct Cases as[(_ & ->)|(V & _)];[reflexivity|contradiction(NZ _ V Z)])
ltac:(intro V;destruct Cases as[(Z & _)|(_ & Cut)];[contradiction(NZ _ V Z)|exact Cut])
Strict Tree TI TL Ord D8 D16 T Read I L N P Run)as NewTree.
assert(Pub:Yj t tab 56=Word(Yr2 p ni root)).
{ unfold Yr2;destruct(decide(p=n2w 0))as[Z|Nonzero].
- apply(YkQ0 s t tab nodes ni ret);[unfold Yc63;rewrite <-Z;auto|exact Read|exact Run].
- destruct Cases as[(Z & _)|(V & Cut)];[contradiction|].
assert(Branch:tag p<>bits)by(intro E;rewrite E in Cut;pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(Ordered p V)as(_ & _ & Children);destruct(Children Branch)as(l & h & Left & _).
rewrite(proj1(YeBo s t tab nodes order cap ni nl n p l ret Layout BI BL BN BP ltac:(congruence)Nonzero T Read I L N P Left Run));exact(proj2 Root). }
assert(Binds:forall k,List.In k YbJl ->exists i,Ya s k i /\w2n i<=cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction;eexists;split;[exact I|exact BI|exact L|exact BL|exact N|exact BN|exact P|exact BP]. }
assert(Header:forall off w,off<88 ->off<>56 ->Yaj s tab off w ->Yaj t tab off w).
{ intros off w Small Other Slot;exact(YdRl _ _ _ _ _ _ _ _ _ Small Other Layout T Read Slot Binds Run). }
split;[exact Layout|split;[exact Count|]];do 4(split;[apply Header;[reflexivity|discriminate|assumption]|]).
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Root)|exact Pub]|split;[exact NewTree|]].
intros j J;rewrite(YgR7 s t tab nodes order cap ni nl n p ret j Layout BI BL BN BP ltac:(lia)T Read I L N P Run).
destruct(Entries j J)as(i & E & V);exists i;unfold YkM;tauto.
Qed.
End Q5B.

Module QlD.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import QbRG Qki QiL Q9h.
Import Qja.
Theorem Y0j {F G} (s:state 64 F)(t:state 64 G)nodes relocated root bits cap live tag:
YIN s nodes root bits cap live tag ->
(forall i off,live i ->off<32 ->
memory t(YbJ relocated i(n2w off))=memory s(YbJ nodes i(n2w off)) /\
(memaddrs s(YbJ nodes i(n2w off)) ->memaddrs t(YbJ relocated i(n2w off)))) ->
YIN t relocated root bits cap live tag.
Proof.
intros(Tree & Root & B & Parents)Frame.
assert(Field:forall i off w,live i ->off<32 ->Ykm s nodes i off w ->Ykm t relocated i off w).
{ intros i off w L Small(V & D);destruct(Frame i off L Small)as(Eq & Dom);split;[unfold Yfa;rewrite Eq;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->YjY t relocated i off=YjY s nodes i off).
{ intros i off L Small;unfold YjY;rewrite(proj1(Frame i off L Small));reflexivity. }
split.
- intros i L;destruct(Tree i L)as(Tag & Bound & Edges);split;[apply Field;[exact L|reflexivity|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff)as(l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|reflexivity|exact Left]|split;[apply Field;[exact L|reflexivity|exact Right]|exact Rest]].
- split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf)as(Pos & Parent).
rewrite(Read i 16 L eq_refl),(Read i 0 L eq_refl);split;[exact Pos|intros Diff].
destruct(Parent Diff)as(P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P eq_refl);auto.
Qed.
End QlD.

Module Q2y.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbta QO4 QaJ QaF QaY QbN QaC.
Open Scope N_scope.
Local Opaque evaluate.
Import QaES QpN QnG Qak QZ Qav.
Import QyN QaX Qfx Qdr.
Lemma YcY8 x y:x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros X Y E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by lia;exact E. Qed.
Section ArrayCopy.
Variable blocks:N.
Hypothesis Size:32*blocks+32<dimword 64.
Definition Ybbt {F} (origin s:state 64 F)src dst count:=
(forall k,k<(4*blocks) ->memory s(src+n2w(8*k))%w=memory origin(src+n2w(8*k))%w) /\
(forall k,k<count ->memory s(dst+n2w(8*k))%w=memory origin(src+n2w(8*k))%w).
Definition Ybqz(src dst:word 64):=forall j k,j<(4*blocks) ->k<(4*blocks) ->
(src+n2w(8*j))%w<>(dst+n2w(8*k))%w.
Lemma YhDX {F} (origin s t:state 64 F)src dst j off:
j+off<(4*blocks) ->Ybqz src dst ->w2n dst+(32*blocks)<dimword 64 ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w(8*j)) ->
Ybbt origin s src dst(j+off) ->evaluate(YbpG(8*off),s)=(None,t) ->
Ya t(strlit "src")src /\Ya t(strlit "dst")dst /\Ya t(strlit "i")(n2w(8*j)) /\Ybbt origin t src dst(j+off+1).
Proof.
intros Small Apart Room Src Dst I[S D]E.
pose proof(YbcY s dst(8*j) (8*off)Dst I)as At;pose proof(YfHo s src(8*j) (8*off)Src I)as Read.
rewrite <-N.mul_add_distr_l in At,Read;destruct(Yuk _ _ _ _ E)as(v & V).
destruct(YWb _ _ _ _ Read V)as(w & -> & Word).
destruct(YbE s t _ _ _ _ At V E)as(_ & New & Old).
pose proof(proj1(Ybi _ _ _ _ E))as L;unfold Ya;rewrite L;repeat split;try assumption.
- intros k K;rewrite Old by(apply Apart;lia);exact(S _ K).
- intros k K;destruct(N.eq_dec k(j+off))as[->|Ne].
+ rewrite New,<-Word;exact(S _ Small).
+ rewrite Old;[apply D;lia|intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
Qed.
Lemma YhD0 {F} (origin s t:state 64 F)src dst j:
j+4<=(4*blocks) ->Ybqz src dst ->w2n dst+(32*blocks)<dimword 64 ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w(8*j)) ->
Ybbt origin s src dst j ->evaluate(YdeI,s)=(None,t) ->Ybbt origin t src dst(j+4).
Proof.
intros Cap Apart Room S D I Z E;unfold YdeI in E.
let rec stores n := lazymatch type of E with evaluate(Seq(YbpG ?offset)_,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(Ya3 _ _ _ _ E)as(mid & Step & More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:Ybbt origin st src dst(j+n))by(replace(j+n)with ltac:(lazymatch type of Z with Ybbt _ _ _ _ ?k=>exact k end)by lia;exact Z);
pose proof(YhDX origin st mid src dst j n ltac:(lia)Apart Room S D I Next Step)as[S' [D' [I' Z']]];clear S D I Z Next Step;rename S' into S,D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in(n+1)in stores m|_=>idtac end in stores 0.
destruct(YcU _ _ _ _ E)as(v & _ & ->);replace(j+4)with(j+3+1)by lia;exact Z.
Qed.
Definition YcHM {F} (origin:state 64 F)src dst s:=
Ya s(strlit "src")src /\Ya s(strlit "dst")dst /\exists j,j<=(4*blocks) /\Ya s(strlit "i")(n2w(8*j)) /\Ybbt origin s src dst j.
Lemma YhDZ {F} (origin s:state 64 F)src dst x:
x+32<=(32*blocks) ->cursor s(strlit "i")(strlit "n")x(32*blocks) ->YcHM origin src dst s ->
Ybqz src dst ->w2n dst+(32*blocks)<dimword 64 ->
YGg(wide_block YAh)s(fun u=>cursor u(strlit "i")(strlit "n")(x+32) (32*blocks) /\YcHM origin src dst u).
Proof.
intros Limit Cur(S & D & j & Small & Index & Words)Apart Room;destruct Cur as(Ix & Len).
assert(Eq:x=8*j)by(apply YcY8;[lia|lia|];unfold Ya in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(Yapp(wide_block YAh)s eq_refl)as Control.
unfold YGg;destruct(evaluate(wide_block YAh,s))as[[res|]u]eqn:E;[destruct res;trivial || contradiction|].
assert(Advance:Ya u(strlit "i")(n2w(x+32))).
{ pose proof(Yor(strlit "i")(wide_block YAh)32 eq_refl s(n2w x)Ix)as A;rewrite E in A;rewrite <-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key(wide_block YAh)=Some 0 ->Ya s key w ->Ya u key w).
{ intros key w Effect Slot;pose proof(Yor _ _ _ Effect s w Slot)as K;rewrite E in K;cbn[Yuo]in K;rewrite(proj1 WORD_ADD_0)in K;exact K. }
split;[split;[exact Advance|exact(Keep(strlit "n")_ eq_refl Len)]|split;[exact(Keep(strlit "src")_ eq_refl S)|split;[exact(Keep(strlit "dst")_ eq_refl D)|exists(j+4);split;[lia|split]]]].
- replace(8*(j+4))with(x+32)by lia;exact Advance.
- rewrite actual_wide_copy in E;exact(YhD0 origin s u src dst j ltac:(lia)Apart Room S D Index Words E).
Qed.
Lemma YhDY {F} (origin s:state 64 F)src dst:
cursor s(strlit "i")(strlit "n")0(32*blocks) ->YcHM origin src dst s ->Ybqz src dst ->w2n dst+(32*blocks)<dimword 64 ->
YGg(Seq(chunk(strlit "i")(strlit "n")32(wide_block YAh))
(chunk(strlit "i")(strlit "n")8(word_block YAh)))s
(fun u=>cursor u(strlit "i")(strlit "n") (32*blocks) (32*blocks) /\Ybbt origin u src dst(4*blocks)).
Proof.
intros C Start Apart Room;apply Ycic;eapply YbV5.
- exact(Ybo9 _ _ 32(wide_block YAh) (32*blocks) (YcHM origin src dst) (fun st H=>H)
ltac:(lia)ltac:(lia) (fun x st Cap Cur Z=>YhDZ _ _ _ _ _ Cap Cur Z Apart Room)0 s ltac:(lia)C Start).
- intros u[End(_ & _ & j & Small & I & Z)].
assert(EndEq:YzR 0(32*blocks)32=32*blocks).
{ unfold YzR,chunk_count;rewrite N.sub_0_r,N.add_0_l,(N.mul_comm 32 blocks),N.div_mul by lia;lia. }
rewrite EndEq in End;change(cursor u(strlit "i")(strlit "n") (32*blocks) (32*blocks))in End.
assert(J:(32*blocks)=8*j)by(apply YcY8;[lia|lia|];pose proof(proj1 End)as V;unfold Ya in V;rewrite I in V;unfold ValWord in V;congruence).
unfold YGg;assert(Skip:evaluate(chunk(strlit "i")(strlit "n")8(word_block YAh),u)=(None,u)).
{ apply YbQf;rewrite(YXf u _ _ 8 true(32*blocks) (32*blocks)End ltac:(lia)ltac:(lia)ltac:(discriminate));destruct(N.leb_spec((32*blocks)+8)(32*blocks));[lia|reflexivity]. }
rewrite Skip;split;[exact End|replace(4*blocks)with j by lia;exact Z].
Qed.
Theorem Yfo3 {F} (s t:state 64 F)src dst v:
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w(32*blocks)) ->
aligned 3 src ->aligned 3 dst ->Ybqz src dst ->w2n dst+(32*blocks)<dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return v),t) ->Ybbt s t src dst(4*blocks).
Proof.
intros S D N As Ad Apart Room E;change(Yh guestFn_memcpy)with(Y2b(strlit "i")(strlit "n")YAh)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0 & u & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in Body.
assert(C:cursor entry(strlit "i")(strlit "n")0(32*blocks))by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Src:Ya entry(strlit "src")src)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
assert(Start:YcHM s src dst entry)by(split;[exact Src|split;[exact Dst|exists 0;split;[lia|split;[exact(proj1 C)|split;[reflexivity|intros j J;lia]]]]]).
pose proof(YhDY s entry src dst C Start Apart Room)as Pass.
destruct(YcG8(If(alignment_test YAh)(Seq(chunk(strlit "i")(strlit "n")32(wide_block YAh))(chunk(strlit "i")(strlit "n")8(word_block YAh)))panLang.Skip)
_ entry _ _(fun u=>cursor u(strlit "i")(strlit "n") (32*blocks) (32*blocks) /\Ybbt s u src dst(4*blocks))
ltac:(unfold YGg;rewrite Yrz;[exact Pass|exact(Yfo4 entry src dst Src Dst As Ad)])Body)as(mid & [Cur Data] & Tail).
unfold scan_suffix in Tail;do 2(rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid))by
(apply YbQf;first[rewrite(YXf mid _ _ 8 true(32*blocks) (32*blocks)Cur ltac:(lia)ltac:(lia)ltac:(discriminate))|
rewrite(YXf mid _ _ 1 false(32*blocks) (32*blocks)Cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];repeat match goal with |-context[?a<=??b]=>destruct(N.leb_spec a b);[lia|] | |-context[?a<??b]=>destruct(N.ltb_spec a b);[lia|]end;reflexivity);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn[result_expr YAh Y1U guestFn_memcpy body evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;[injection Tail as <- <-;exact Data|discriminate Tail].
Qed.
End ArrayCopy.
End Q2y.

Module Q1E.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import QZ Q2y QiL.
Lemma YbTZ base(idx:word 64)lane:
YbJ base idx(n2w(8*lane))=(base+n2w(8*(4*w2n idx+lane)))%w.
Proof.
unfold YbJ;rewrite <-(n2w_w2n idx)at 1;rewrite word_mul_n2w,word_add_n2w;f_equal;f_equal;lia.
Qed.
Lemma YfQn blocks src dst:
w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
Ybqz blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n)in Same;rewrite !Yq in Same by lia;lia.
Qed.
End Q1E.

Module QaZG.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QbMO.
Import alignment.
Lemma Ybxv {F} key off width q cap stride d(s t:state 64 F)tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,YwB s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
YJc s tab heap cap stride ->
evaluate(YacV key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),YJc w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
Yj w tab off=panSem.Word heap /\ aligned 3 next /\ (forall cell,w2n cell+8<=w2n heap ->cell<>(tab+n2w off)%w ->memory w cell=memory s cell) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code & T & Loc & N & Hp & Below & Limit)E.
destruct(Yex1 key _ _ s t heap _ ret Code Hp Limit(Ya4G _ _ _ _ _ N(Width _ Loc))E)
as(u & fin & next & Exact & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert(U:Ya u(strlit "t")tab /\ YwB u cap stride /\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old & Str);unfold YwB,Ya in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (YeB off)_ heap((cap+1)*d)Cu Dest(YaVN _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YzT(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(YbE _ _ _(Var Local key)_ _(Ybc v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(Ybi _ _ _ _ Put)as(Lw & Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:YwB w cap stride)by(unfold YwB,Ya in *;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YJc;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[rewrite Exact;apply aligned_align|split;[|auto]]]].
intros cell Low Diff;rewrite Other by exact Diff;rewrite Outside by(left;exact Low);rewrite Mu;reflexivity.
Qed.
End QaZG.

Module QaHj.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import alignment.
Import QaU1 QiL Q1E QyN.
Lemma Yejw {F} (s t:state 64 F)de ne tab off old:
Ya s(strlit "t")tab ->Yj s tab off=Word old ->
evaluate(copy_call de(YeB off)ne,s)=(None,t) ->eval s(YeB off)=Some(ValWord old).
Proof.
intros T Cell Run;destruct(YbI _ _ _ _ _ Run I)as(vs & pc & ls & sh & rv & u & Args & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval s de)as[destv|];[|discriminate Args];destruct(eval s(YeB off))as[v|]eqn:Read;[|discriminate Args].
destruct(YWb s _ _ _(Ybc s _ tab(n2w off)T)Read)as(w & -> & M).
unfold Yj in Cell;rewrite Cell in M;injection M as <-;reflexivity.
Qed.
End QaHj.

Module Qa0O.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import alignment.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Lemma YcR2 {F} (s t:state 64 F)tab cap ret:
Ya s(strlit "t")tab ->Ya s(strlit "ncap")(n2w(2*cap)) ->
evaluate(Yarj,s)=(Some(panSem.Return ret),t) ->
forall cell,cell<>(tab+n2w 16)%w ->cell<>(tab+n2w 80)%w ->memory t cell=memory s cell.
Proof.
intros T N E cell Dist16 Dist80.
destruct(YcM _ _ _ _ _ _ E)as(u & First & Tail).
destruct(Yuk _ _ _ _ First)as(v & V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(YeB 16))as[[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 16)T)V First)as(_ & _ & Other1).
destruct(Ybi _ _ _ _ First)as(Lu & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcM _ _ _ _ _ _ Tail)as(z & Put & Ret).
destruct(YbE _ _ _(Var Local(strlit "ncap"))_ _(Ybc _ _ _(n2w 80)Tu)Nu Put)as(_ & Stored & Other2).
rewrite(YoG _ _ _ Ret);change(memory z cell=memory s cell);rewrite Other2,Other1 by assumption;reflexivity.
Qed.
Lemma YgrV base(idx:word 64)lane cap:
w2n idx<=cap ->lane<4 ->w2n base+32*(cap+1)<dimword 64 ->
w2n base<=w2n(YbJ base idx(n2w(8*lane))) /\w2n(YbJ base idx(n2w(8*lane)))+8<=w2n base+32*(cap+1).
Proof. intros Ix L Room;rewrite YbTZ,Yq by lia;lia. Qed.
End Qa0O.

Module QbcW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Theorem Yh81 {F} (s t:state 64 F)src dst blocks v:
32*blocks+32<dimword 64 ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w(32*blocks)) ->
aligned 3 src ->aligned 3 dst ->w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return v),t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(YbJ dst i(n2w(8*lane)))=memory s(YbJ src i(n2w(8*lane))).
Proof.
intros Size S D N As Ad Apart Room Run i lane I L.
destruct(Yfo3 blocks Size s t src dst v S D N As Ad(YfQn blocks src dst Apart Room)Room Run)as(_ & Target).
rewrite !YbTZ,Target by lia;reflexivity.
Qed.

Lemma YjNf {F} (s t:state 64 F)de se ne src dst blocks:
code s=Yi ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(YbJ dst i(n2w(8*lane)))=memory s(YbJ src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(YbI _ _ _ _ _ Run I)as(vs & pc & ls & sh & rv & u & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,S,N in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call;exact(Yh81 entry u src dst blocks rv Size eq_refl eq_refl eq_refl As Ad Apart Room Call)end.
Qed.

Lemma YjNr {F} (s t:state 64 F)tab heap old cap stride q ret:
YJc s tab heap cap stride ->Yj s tab 40=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+32*(cap+1)<=w2n heap ->
(2*cap+1)*32<dimword 64 ->(cap+1)*32+32<dimword 64 ->
evaluate(YacV(strlit "nodes")40(panLang.Const(n2w 32))q,s)=(Some(panSem.Return ret),t) ->
exists(w fin:state 64 F)next,YJc w tab next cap stride /\w2n heap+(2*cap+1)*32<=w2n next /\Yj w tab 40=Word heap /\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\
forall i lane,w2n i<=cap ->lane<4 ->memory w(YbJ heap i(n2w(8*lane)))=memory s(YbJ old i(n2w(8*lane))).
Proof.
intros(Code & T & Loc & N & Hp & Below & Limit)Old As Ad Apart Large Small E.
destruct(Ydy4(strlit "nodes")_ _ s t heap _ ret Code Hp Limit(Ya4G _ _ _ _ _ N(eq_refl:eval s(panLang.Const(n2w 32))=Some(ValWord(n2w 32))))E)
as(u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:YwB u cap stride)by(destruct Loc as(I & K);unfold YwB,Ya in *;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:Ya u(strlit "nodes")heap)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+32*(cap+1)<dimword 64)by(pose proof(w2n_lt next);lia).
assert(Source:eval u(YeB 40)=Some(ValWord old))by(eapply Yejw;[exact Tu|unfold Yj;rewrite Mu;exact Old|exact Copy]).
pose proof(YaVN u _ cap 32(proj1 Locu) (eq_refl:eval u(panLang.Const(n2w 32))=Some(ValWord(n2w 32))))as Bytes.
rewrite N.mul_comm in Bytes.
pose proof(YjNf u v(Var Local(strlit "nodes"))_ _ old heap(cap+1)Cu Dest Source Bytes ltac:(lia)As Ad Apart Room Copy)as Moved.
pose proof(proj1(YxW _ _ _ _ Copy))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v(strlit "nodes")heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(YbE _ _ _(Var Local(strlit "nodes"))_ _(Ybc v _ _(n2w 40)Tv)Dv Put)as(_ & Slot & Other).
assert(Global:globals v=globals u)by exact(globals_check_sound _ YzT(copy_call _ _ _)eq_refl u v _ Cu Copy).
destruct(Ybi _ _ _ _ Put)as(Lw & Gw).
assert(Ew:YJc w tab next cap stride).
{ unfold YJc;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold Ya;rewrite Lw;exact Tv|split;[unfold YwB,Ya in *;rewrite Lw,Lv;exact Locu|]].
split;[unfold Ya;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold Yo;rewrite Gw,Global;exact Hu|split;lia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i lane Ix L;rewrite Other.
- specialize(Moved i lane ltac:(lia)L);rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n)in Eq;rewrite YbTZ,!Yq in Eq by lia;lia.
Qed.

Theorem YiXK {F} (s t:state 64 F)tab heap old cap stride ret:
YJc s tab heap cap stride ->Yj s tab 40=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
YjO cap stride ->YjW cap stride ->
evaluate(YN9,s)=(Some(panSem.Return ret),t) ->
exists nodes,Yj t tab 40=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx lane,w2n idx<=cap ->lane<4 ->memory t(YbJ nodes idx(n2w(8*lane)))=memory s(YbJ old idx(n2w(8*lane))).
Proof.
intros Entry Old Align Low End Fit Large Run;unfold YN9 in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(Ybxv(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry Run)as(nodes & w & fin & Ew & KeyRoom & _ & AlignNew & KeepK & R1 & F1).
assert(Hdr:Yj w tab 40=Word old).
{ unfold Yj;rewrite KeepK;[exact Old|rewrite Yq by(pose proof(w2n_lt heap);lia);lia|frame_offsets]. }
destruct(YjNr w fin tab nodes old cap stride _ ret Ew Hdr Align AlignNew ltac:(lia)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))R1)as(x & z & order & Ex & NodeRoom & Ptr & R2 & F2 & Copied).
destruct(Ybxv(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop & y & last & Ey & OrderRoom & _ & _ & KeepO & R3 & F3).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(YcR2 y last tab cap ret Ty Ny R3)as Finish.
assert(BelowOrder:w2n tab+88<=w2n order)by lia.
exists nodes;split.
- unfold Yj;rewrite <-F1,<-F2,<-F3,Finish,KeepO;try frame_offsets;[exact Ptr|rewrite Yq by(pose proof(w2n_lt order);lia);lia].
- split;[exact AlignNew|split;[lia|]];intros idx lane I L.
pose proof(YgrV old idx lane cap I L ltac:(pose proof(w2n_lt heap);lia))as(OldLow & OldHigh).
pose proof(YgrV nodes idx lane cap I L ltac:(pose proof(w2n_lt order);lia))as(NewLow & NewHigh).
assert(Header:forall(f:N),f<=80 ->w2n(tab+n2w f)%w=w2n tab+f)by(intros;apply Yq;pose proof(w2n_lt old);lia).
specialize(Copied idx lane I L);rewrite <-F1,<-F2,<-F3,Finish,KeepO;
try solve[lia|intro E;apply(f_equal w2n)in E;rewrite Header in E by lia;lia].
rewrite Copied,KeepK;[reflexivity|lia|intro E;apply(f_equal w2n)in E;rewrite Header in E by lia;lia].
Qed.

Theorem YiXW {F} (s t:state 64 F)tab heap old cap stride ret:
code s=Yi -> Ya s(strlit "t")tab -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) ->
Yj s tab 40=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> exists nodes,Yj t tab 40=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx lane,w2n idx<=cap ->lane<4 ->memory t(YbJ nodes idx(n2w(8*lane)))=memory s(YbJ old idx(n2w(8*lane))).
Proof.
intros Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YiXK st last tab heap old cap stride ret);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End]end.
unfold YJc;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QbcW.

Module Qbea.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import QbRG Qki QiL Q9h.
Import Qja.
Theorem YgYc {F G} (s:state 64 F)(t:state 64 G)nodes relocated root bits cap live tag:
YIN s nodes root bits cap live tag ->
(forall i off,live i ->List.In off[0;8;16;24] ->
memory t(YbJ relocated i(n2w off))=memory s(YbJ nodes i(n2w off)) /\
(memaddrs s(YbJ nodes i(n2w off)) ->memaddrs t(YbJ relocated i(n2w off)))) ->
YIN t relocated root bits cap live tag.
Proof.
intros(Tree & Root & B & Parents)Frame.
assert(Field:forall i off w,live i ->List.In off[0;8;16;24] ->Ykm s nodes i off w ->Ykm t relocated i off w).
{ intros i off w L Small(V & D);destruct(Frame i off L Small)as(Eq & Dom);split;[unfold Yfa;rewrite Eq;exact V|auto]. }
assert(Read:forall i off,live i ->List.In off[0;8;16;24] ->YjY t relocated i off=YjY s nodes i off).
{ intros i off L Small;unfold YjY;rewrite(proj1(Frame i off L Small));reflexivity. }
split.
- intros i L;destruct(Tree i L)as(Tag & Bound & Edges);split;[apply Field;[exact L|cbn;auto|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff)as(l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|cbn;auto|exact Left]|split;[apply Field;[exact L|cbn;auto|exact Right]|exact Rest]].
- split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf)as(Pos & Parent).
rewrite(Read i 16 L ltac:(cbn;auto)),(Read i 0 L ltac:(cbn;auto));split;[exact Pos|intros Diff].
destruct(Parent Diff)as(P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P ltac:(cbn;auto));auto.
Qed.
End Qbea.

Module QaJB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbta QO4 QaJ QaF QaY QbN QaC.
Open Scope N_scope.
Local Opaque evaluate.
Import QaES QpN QnG Qak QZ Qav.
Import QyN QaX Qfx Qdr.
Import Q2y.
Section SlotCopy.
Variable blocks:N.
Hypothesis Size:8*blocks+32<dimword 64.
Definition Ybk8 {F} (origin s:state 64 F)src dst count:=
(forall k,k<(blocks) ->memory s(src+n2w(8*k))%w=memory origin(src+n2w(8*k))%w) /\
(forall k,k<count ->memory s(dst+n2w(8*k))%w=memory origin(src+n2w(8*k))%w).
Definition Ybd0(src dst:word 64):=forall j k,j<(blocks) ->k<(blocks) ->
(src+n2w(8*j))%w<>(dst+n2w(8*k))%w.
Lemma Yg8e {F} (origin s t:state 64 F)src dst j off:
j+off<(blocks) ->Ybd0 src dst ->w2n dst+(8*blocks)<dimword 64 ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w(8*j)) ->
Ybk8 origin s src dst(j+off) ->evaluate(YbpG(8*off),s)=(None,t) ->
Ya t(strlit "src")src /\Ya t(strlit "dst")dst /\Ya t(strlit "i")(n2w(8*j)) /\Ybk8 origin t src dst(j+off+1).
Proof.
intros Small Apart Room Src Dst I[S D]E.
pose proof(YbcY s dst(8*j) (8*off)Dst I)as At;pose proof(YfHo s src(8*j) (8*off)Src I)as Read.
rewrite <-N.mul_add_distr_l in At,Read;destruct(Yuk _ _ _ _ E)as(v & V).
destruct(YWb _ _ _ _ Read V)as(w & -> & Word).
destruct(YbE s t _ _ _ _ At V E)as(_ & New & Old).
pose proof(proj1(Ybi _ _ _ _ E))as L;unfold Ya;rewrite L;repeat split;try assumption.
- intros k K;rewrite Old by(apply Apart;lia);exact(S _ K).
- intros k K;destruct(N.eq_dec k(j+off))as[->|Ne].
+ rewrite New,<-Word;exact(S _ Small).
+ rewrite Old;[apply D;lia|intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
Qed.
Lemma YleF {F} (origin s t:state 64 F)src dst j:
j+4<=(blocks) ->Ybd0 src dst ->w2n dst+(8*blocks)<dimword 64 ->
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w(8*j)) ->
Ybk8 origin s src dst j ->evaluate(YdeI,s)=(None,t) ->Ybk8 origin t src dst(j+4).
Proof.
intros Cap Apart Room S D I Z E;unfold YdeI in E.
let rec stores n := lazymatch type of E with evaluate(Seq(YbpG ?offset)_,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(Ya3 _ _ _ _ E)as(mid & Step & More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:Ybk8 origin st src dst(j+n))by(replace(j+n)with ltac:(lazymatch type of Z with Ybk8 _ _ _ _ ?k=>exact k end)by lia;exact Z);
pose proof(Yg8e origin st mid src dst j n ltac:(lia)Apart Room S D I Next Step)as[S' [D' [I' Z']]];clear S D I Z Next Step;rename S' into S,D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in(n+1)in stores m|_=>idtac end in stores 0.
destruct(YcU _ _ _ _ E)as(v & _ & ->);replace(j+4)with(j+3+1)by lia;exact Z.
Qed.
Definition YbQk {F} (origin:state 64 F)src dst s:=
Ya s(strlit "src")src /\Ya s(strlit "dst")dst /\exists j,j<=(blocks) /\Ya s(strlit "i")(n2w(8*j)) /\Ybk8 origin s src dst j.
Lemma YleE {F} (origin s:state 64 F)src dst x:
x+32<=(8*blocks) ->cursor s(strlit "i")(strlit "n")x(8*blocks) ->YbQk origin src dst s ->
Ybd0 src dst ->w2n dst+(8*blocks)<dimword 64 ->
YGg(wide_block YAh)s(fun u=>cursor u(strlit "i")(strlit "n")(x+32) (8*blocks) /\YbQk origin src dst u).
Proof.
intros Limit Cur(S & D & j & Small & Index & Words)Apart Room;destruct Cur as(Ix & Len).
assert(Eq:x=8*j)by(apply YcY8;[lia|lia|];unfold Ya in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(Yapp(wide_block YAh)s eq_refl)as Control.
unfold YGg;destruct(evaluate(wide_block YAh,s))as[[res|]u]eqn:E;[destruct res;trivial || contradiction|].
assert(Advance:Ya u(strlit "i")(n2w(x+32))).
{ pose proof(Yor(strlit "i")(wide_block YAh)32 eq_refl s(n2w x)Ix)as A;rewrite E in A;rewrite <-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key(wide_block YAh)=Some 0 ->Ya s key w ->Ya u key w).
{ intros key w Effect Slot;pose proof(Yor _ _ _ Effect s w Slot)as K;rewrite E in K;cbn[Yuo]in K;rewrite(proj1 WORD_ADD_0)in K;exact K. }
split;[split;[exact Advance|exact(Keep(strlit "n")_ eq_refl Len)]|split;[exact(Keep(strlit "src")_ eq_refl S)|split;[exact(Keep(strlit "dst")_ eq_refl D)|exists(j+4);split;[lia|split]]]].
- replace(8*(j+4))with(x+32)by lia;exact Advance.
- rewrite actual_wide_copy in E;exact(YleF origin s u src dst j ltac:(lia)Apart Room S D Index Words E).
Qed.
Lemma YleC {F} (origin s:state 64 F)src dst x:
x+8<=(8*blocks) ->cursor s(strlit "i")(strlit "n")x(8*blocks) ->YbQk origin src dst s ->
Ybd0 src dst ->w2n dst+(8*blocks)<dimword 64 ->
YGg(word_block YAh)s(fun u=>cursor u(strlit "i")(strlit "n")(x+8) (8*blocks) /\YbQk origin src dst u).
Proof.
intros Limit Cur(S & D & j & Small & Index & Words)Apart Room;destruct Cur as(Ix & Len).
assert(Eq:x=8*j)by(apply YcY8;[lia|lia|];unfold Ya in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(Yapp(word_block YAh)s eq_refl)as Control.
unfold YGg;destruct(evaluate(word_block YAh,s))as[[res|]u]eqn:E;[destruct res;trivial || contradiction|].
assert(Advance:Ya u(strlit "i")(n2w(x+8))).
{ pose proof(Yor(strlit "i")(word_block YAh)8 eq_refl s(n2w x)Ix)as A;rewrite E in A;rewrite <-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key(word_block YAh)=Some 0 ->Ya s key w ->Ya u key w).
{ intros key w Effect Slot;pose proof(Yor _ _ _ Effect s w Slot)as K;rewrite E in K;cbn[Yuo]in K;rewrite(proj1 WORD_ADD_0)in K;exact K. }
split;[split;[exact Advance|exact(Keep(strlit "n")_ eq_refl Len)]|split;[exact(Keep(strlit "src")_ eq_refl S)|split;[exact(Keep(strlit "dst")_ eq_refl D)|exists(j+1);split;[lia|split]]]].
- replace(8*(j+1))with(x+8)by lia;exact Advance.
- change(evaluate(Seq(YbpG 0)(Assign Local(strlit "i")(increment(strlit "i")(n2w 8))),s)=(None,u))in E.
destruct(Ya3 _ _ _ _ E)as(v & Put & End);destruct(YcU _ _ _ _ End)as(w & _ & ->).
destruct(Yg8e origin s v src dst j 0 ltac:(lia)Apart Room S D Index ltac:(rewrite N.add_0_r;exact Words)Put)as(_ & _ & _ & New).
now rewrite N.add_0_r in New.
Qed.
Lemma YleD {F} (origin s:state 64 F)src dst:
cursor s(strlit "i")(strlit "n")0(8*blocks) ->YbQk origin src dst s ->Ybd0 src dst ->w2n dst+(8*blocks)<dimword 64 ->
YGg(Seq(chunk(strlit "i")(strlit "n")32(wide_block YAh))
(chunk(strlit "i")(strlit "n")8(word_block YAh)))s
(fun u=>cursor u(strlit "i")(strlit "n") (8*blocks) (8*blocks) /\Ybk8 origin u src dst(blocks)).
Proof.
intros C Start Apart Room;apply Ycic;eapply YbV5.
- exact(Ybo9 _ _ 32(wide_block YAh) (8*blocks) (YbQk origin src dst) (fun st H=>H)
ltac:(lia)ltac:(lia) (fun x st Cap Cur Z=>YleE _ _ _ _ _ Cap Cur Z Apart Room)0 s ltac:(lia)C Start).
- intros u[End Progress].
set(m:=YzR 0(8*blocks)32)in *.
assert(EndRange:m<=8*blocks /\ m mod 8=0).
{ unfold m,YzR,chunk_count;rewrite N.sub_0_r,N.add_0_l;split;lia. }
eapply YbV5.
+ exact(Ybo9 _ _ 8(word_block YAh) (8*blocks) (YbQk origin src dst) (fun st H=>H)
ltac:(lia)ltac:(lia) (fun x st Cap Cur Z=>YleC _ _ _ _ _ Cap Cur Z Apart Room)m u ltac:(lia)End Progress).
+ intros v[Final(_ & _ & j & Small & I & Z)].
assert(Eq:YzR m(8*blocks)8=8*blocks)by(unfold YzR,chunk_count;lia).
rewrite Eq in Final;split;[exact Final|].
assert(J:8*blocks=8*j)by(apply YcY8;[lia|lia|];pose proof(proj1 Final)as V;unfold Ya in V;rewrite I in V;unfold ValWord in V;congruence).
assert(j=blocks)by lia;subst j;exact Z.
Qed.
Theorem Yd9O {F} (s t:state 64 F)src dst v:
Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w(8*blocks)) ->
aligned 3 src ->aligned 3 dst ->Ybd0 src dst ->w2n dst+(8*blocks)<dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return v),t) ->Ybk8 s t src dst(blocks).
Proof.
intros S D N As Ad Apart Room E;change(Yh guestFn_memcpy)with(Y2b(strlit "i")(strlit "n")YAh)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0 & u & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in Body.
assert(C:cursor entry(strlit "i")(strlit "n")0(8*blocks))by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Src:Ya entry(strlit "src")src)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
assert(Start:YbQk s src dst entry)by(split;[exact Src|split;[exact Dst|exists 0;split;[lia|split;[exact(proj1 C)|split;[reflexivity|intros j J;lia]]]]]).
pose proof(YleD s entry src dst C Start Apart Room)as Pass.
destruct(YcG8(If(alignment_test YAh)(Seq(chunk(strlit "i")(strlit "n")32(wide_block YAh))(chunk(strlit "i")(strlit "n")8(word_block YAh)))panLang.Skip)
_ entry _ _(fun u=>cursor u(strlit "i")(strlit "n") (8*blocks) (8*blocks) /\Ybk8 s u src dst(blocks))
ltac:(unfold YGg;rewrite Yrz;[exact Pass|exact(Yfo4 entry src dst Src Dst As Ad)])Body)as(mid & [Cur Data] & Tail).
unfold scan_suffix in Tail;do 2(rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid))by
(apply YbQf;first[rewrite(YXf mid _ _ 8 true(8*blocks) (8*blocks)Cur ltac:(lia)ltac:(lia)ltac:(discriminate))|
rewrite(YXf mid _ _ 1 false(8*blocks) (8*blocks)Cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];repeat match goal with |-context[?a<=??b]=>destruct(N.leb_spec a b);[lia|] | |-context[?a<??b]=>destruct(N.ltb_spec a b);[lia|]end;reflexivity);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn[result_expr YAh Y1U guestFn_memcpy body evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;[injection Tail as <- <-;exact Data|discriminate Tail].
Qed.
End SlotCopy.
End QaJB.

Module QaoI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Qd0 QaJB.
Lemma YagQ order(i:word 64):Ye8 order i=(order+n2w(8*w2n i))%w.
Proof. unfold Ye8;rewrite <-(n2w_w2n i)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. Qed.
Theorem Yh82 {F} (s t:state 64 F)src dst blocks v:
8*blocks+32<dimword 64 ->Ya s(strlit "src")src ->Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w(8*blocks)) ->
aligned 3 src ->aligned 3 dst ->w2n src+8*blocks<=w2n dst ->w2n dst+8*blocks<dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return v),t) ->
forall i,w2n i<blocks ->memory t(Ye8 dst i)=memory s(Ye8 src i).
Proof.
intros Size S D N As Ad Apart Room Run i I.
assert(Separated:Ybd0 blocks src dst)by(intros j k J K Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia).
destruct(Yd9O blocks Size s t src dst v S D N As Ad Separated Room Run)as(_ & Target).
rewrite !YagQ,Target by lia;reflexivity.
Qed.

Lemma YeM1 {F} (s t:state 64 F)de se ne src dst blocks:
code s=Yi ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(8*blocks))) ->8*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->w2n src+8*blocks<=w2n dst ->w2n dst+8*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i,w2n i<blocks ->memory t(Ye8 dst i)=memory s(Ye8 src i).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(YbI _ _ _ _ _ Run I)as(vs & pc & ls & sh & rv & u & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,S,N in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call;exact(Yh82 entry u src dst blocks rv Size eq_refl eq_refl eq_refl As Ad Apart Room Call)end.
Qed.

Lemma YjTn {F} (s t:state 64 F)tab heap old cap stride q ret:
YJc s tab heap cap stride ->Yj s tab 48=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+8*(cap+1)<=w2n heap ->
(2*cap+1)*8<dimword 64 ->(cap+1)*8+32<dimword 64 ->
evaluate(YacV(strlit "order")48(panLang.Const(n2w 8))q,s)=(Some(panSem.Return ret),t) ->
exists(w fin:state 64 F)next,YJc w tab next cap stride /\w2n heap+(2*cap+1)*8<=w2n next /\Yj w tab 48=Word heap /\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\
forall i,w2n i<=cap ->memory w(Ye8 heap i)=memory s(Ye8 old i).
Proof.
intros(Code & T & Loc & N & Hp & Below & Limit)Old As Ad Apart Large Small E.
destruct(Ydy4(strlit "order")_ _ s t heap _ ret Code Hp Limit(Ya4G _ _ _ _ _ N(eq_refl:eval s(panLang.Const(n2w 8))=Some(ValWord(n2w 8))))E)
as(u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:YwB u cap stride)by(destruct Loc as(I & K);unfold YwB,Ya in *;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:Ya u(strlit "order")heap)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+8*(cap+1)<dimword 64)by(pose proof(w2n_lt next);lia).
assert(Source:eval u(YeB 48)=Some(ValWord old))by(eapply Yejw;[exact Tu|unfold Yj;rewrite Mu;exact Old|exact Copy]).
pose proof(YaVN u _ cap 8(proj1 Locu) (eq_refl:eval u(panLang.Const(n2w 8))=Some(ValWord(n2w 8))))as Bytes.
rewrite N.mul_comm in Bytes.
pose proof(YeM1 u v(Var Local(strlit "order"))_ _ old heap(cap+1)Cu Dest Source Bytes ltac:(lia)As Ad Apart Room Copy)as Moved.
pose proof(proj1(YxW _ _ _ _ Copy))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v(strlit "order")heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(YbE _ _ _(Var Local(strlit "order"))_ _(Ybc v _ _(n2w 48)Tv)Dv Put)as(_ & Slot & Other).
assert(Global:globals v=globals u)by exact(globals_check_sound _ YzT(copy_call _ _ _)eq_refl u v _ Cu Copy).
destruct(Ybi _ _ _ _ Put)as(Lw & Gw).
assert(Ew:YJc w tab next cap stride).
{ unfold YJc;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold Ya;rewrite Lw;exact Tv|split;[unfold YwB,Ya in *;rewrite Lw,Lv;exact Locu|]].
split;[unfold Ya;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold Yo;rewrite Gw,Global;exact Hu|split;lia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i Ix;rewrite Other.
- specialize(Moved i ltac:(lia));rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n)in Eq;rewrite YagQ,!Yq in Eq by lia;lia.
Qed.
End QaoI.

Module Qbhu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import QaoI Qd0.
Theorem YiXM {F} (s t:state 64 F)tab heap old cap stride ret:
YJc s tab heap cap stride ->Yj s tab 48=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
YjO cap stride ->YjW cap stride ->
evaluate(YN9,s)=(Some(panSem.Return ret),t) ->
exists nodes,Yj t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx,w2n idx<=cap ->memory t(Ye8 nodes idx)=memory s(Ye8 old idx).
Proof.
intros Entry Old Align Low End Fit Large Run;unfold YN9 in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(Ybxv(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry Run)as(nodes & w & fin & Ew & KeyRoom & _ & AlignNew & KeepK & R1 & F1).
destruct(Ybxv(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order & x & z & Ex & NodeRoom & _ & AO & KeepN & R2 & F2).
assert(Header:forall(f:N),f<=80 ->w2n(tab+n2w f)%w=w2n tab+f)by(intros;apply Yq;pose proof(w2n_lt old);lia).
assert(Hdr:Yj x tab 48=Word old).
{ unfold Yj;rewrite KeepN,KeepK;try frame_offsets;try(rewrite Header by lia;lia);exact Old. }
destruct(YjTn x z tab order old cap stride _ ret Ex Hdr Align AO ltac:(lia)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))R2)as(y & last & stop & Ey & OrderRoom & Ptr & R3 & F3 & Copied).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(YcR2 y last tab cap ret Ty Ny R3)as Finish.
exists order;split.
- unfold Yj;rewrite <-F1,<-F2,<-F3,Finish;try frame_offsets;exact Ptr.
- split;[exact AO|split;[lia|]];intros i I.
assert(Src:w2n(Ye8 old i)=w2n old+8*w2n i)by(rewrite YagQ;apply Yq;pose proof(w2n_lt heap);lia).
assert(Dst:w2n(Ye8 order i)=w2n order+8*w2n i)by(rewrite YagQ;apply Yq;pose proof(w2n_lt stop);lia).
rewrite <-F1,<-F2,<-F3,Finish,(Copied i I),KeepN,KeepK;
try solve[reflexivity|lia|intro E;apply(f_equal w2n)in E;rewrite Header in E by lia;lia].
Qed.

Theorem YiXX {F} (s t:state 64 F)tab heap old cap stride ret:
code s=Yi -> Ya s(strlit "t")tab -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) ->
Yj s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> exists nodes,Yj t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx,w2n idx<=cap ->memory t(Ye8 nodes idx)=memory s(Ye8 old idx).
Proof.
intros Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YiXM st last tab heap old cap stride ret);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End]end.
unfold YJc;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qbhu.

Module Qbhv.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Theorem YiYf {F} (s t:state 64 F)tab heap cap stride field ret:
field=56 ->
code s=Yi -> Ya s(strlit "t")tab -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> Ybfj s t tab cap field.
Proof.
intros Field Code T Hp Low Lim D C Ds S Fits Large E.
assert(Post:@YcR5 F field cap stride YN9).
{ unfold YN9;apply(Ycod _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(Ycod _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(Ycod _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply YcR4;lia. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(Post st last tab heap ret);try exact Code;try exact Hp;try assumption end;
unfold YwB,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qbhv.

Module Q4T.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QnO QOV QlD Q2i QgP QwX.
Definition YMK {F} (s:state 64 F)tab nodes order root bytes pos nl cap live tag:=
Yaj s tab 56 root /\ YIN s nodes root(bytes*n2w 8)%w cap live tag /\
Ykm s nodes nl 24(bytes*n2w 8)%w /\Yfa s nodes nl 16 pos /\
forall j,w2n j<w2n(pos+n2w 1)%w ->exists i,memory s(Ye8 order j)=Word i /\(live i \/i=nl).
End Q4T.

Module QcBQ.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44.
Import Qk3 Qjd.
Definition YcJI:exp 64:=Var Local(strlit "b").
Definition YdCy:exp 64:=LoadByte(Op Add[Var Local(strlit "key");panLang.Shift ast.Lsr YcJI(panLang.Const(n2w 3))]).
Definition Yd5C:exp 64:=Op And[YcJI;panLang.Const(n2w 7)].
Definition YcVt:exp 64:=Cmp Equal(Op And[panLang.Shift ast.Lsr YdCy(Op Sub[panLang.Const(n2w 7);Yd5C]);panLang.Const(n2w 1)])(panLang.Const(n2w 0)).
Lemma Ykhz {F} (s:state 64 F)a b:Ya s(strlit "key")a ->Ya s(strlit "b")b ->
eval s YdCy=option_map(fun x=>ValWord(w2w x:word 64))(Yg7 s(a+n2w(w2n b/8))%w).
Proof.
intros A B;cbn[YdCy YcJI eval extra.OPT_MMAP];rewrite A,B.
change(match Yg7 s(a+(word_lsr b 3+n2w 0))%w with Some x=>Some(ValWord(w2w x:word 64))|None=>None end=option_map(fun x=>ValWord(w2w x:word 64))(Yg7 s(a+n2w(w2n b/8))%w)).
rewrite(proj1 WORD_ADD_0),word_lsr_n2w_div;reflexivity.
Qed.
Lemma YlOQ {F} (s:state 64 F)b:Ya s(strlit "b")b ->
eval s Yd5C=Some(ValWord(n2w(w2n b mod 8))).
Proof.
intro B;cbn[Yd5C YcJI eval extra.OPT_MMAP];rewrite B.
change(Some(ValWord(word_and b(word_and(n2w 7)word_T)))=Some(ValWord(n2w(w2n b mod 8)))).
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones;reflexivity.
Qed.
Lemma YeDB {F} (s:state 64 F)a b:
Ya s(strlit "key")a ->Ya s(strlit "b")b ->
eval s YcVt=option_map(fun bit:bool=>ValWord(if bit then(n2w 0:word 64)else n2w 1))(Yc6 s a b).
Proof.
intros A B;pose proof(Ykhz s a b A B)as P;pose proof(YlOQ s b B)as W.
unfold YcVt;cbn[eval extra.OPT_MMAP]in P,W |- *;rewrite P,W.
unfold Yc6;destruct(Yg7 s(a+n2w(w2n b/8))%w)as[byte|];[|reflexivity].
set(j:=w2n b mod 8);assert(J:j<8)by(apply N.mod_lt;discriminate).
assert(Ids: j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
unfold Y7n,YaFZ,w2w;cbn[option_map];destruct Ids as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]].
all:match goal with |-context[bool_decide(?w=n2w 0)]=>destruct(bool_decide(w=n2w 0))eqn:Z end.
all:lazymatch type of Z with ?q=_=>lazymatch goal with |- @eq _ _ ?rhs =>change(Some(ValWord(if q then(n2w 1:word 64)else n2w 0))=rhs);rewrite Z;reflexivity end end.
Qed.
End QcBQ.

Module QcTc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Q2H QFl Qbd Qb3 Qdn Qay Qa5.
Import QgP QcBQ Qk3.
Lemma YkVB {F} (s t:state 64 F)nodes i bits b l h key r :
Ya s(strlit "key")key ->
Ya s(strlit "nodes")nodes -> Ya s(strlit "n")i -> Ya s(strlit "keybits")bits ->
Ykm s nodes i 24 b -> (b<>bits -> Ykm s nodes i 8 l /\ Ykm s nodes i 16 h) ->
evaluate(leaf_body,s)=(r,t) -> YmW r=true ->
b<>bits /\ exists bit:bool,Yc6 s key b=Some bit /\ t=set_var(strlit "n") (ValWord(if bit then h else l))s.
Proof.
intros Key B I Bits(Val & Dom)Links E Repeats.
pose proof(Yar9 s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yh,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YGC in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
destruct(bool_decide _)in E;[|injection E as <- <-;discriminate Repeats].
set(u:=set_var(strlit "b") (ValWord b)s)in *.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[res z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Bu:Ya u(strlit "b")b)by apply YaS.
assert(Ku:Ya u(strlit "keybits")bits)by(apply Yav;[discriminate|exact Bits]).
change(set_locals(locals s |+ (strlit "b",ValWord b))s)with u in Body;rewrite Bu,Ku in Body;cbn[ValWord word_cmp]in Body;destruct(bool_decide(b=bits))eqn:Same.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;cbn[evaluate_body]in Body.
injection Body as <- <-;discriminate Repeats.
- assert(Diff:b<>bits)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
split;[exact Diff|];destruct(Links Diff)as[(Vl & Dl) (Vh & Dh)].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
assert(N:Ya u(strlit "nodes")nodes)by(apply Yav;[discriminate|exact B]).
assert(J:Ya u(strlit "n")i)by(apply Yav;[discriminate|exact I]).
lazymatch type of Body with context[eval u ?g]=>change g with YcVt in Body end;rewrite(YeDB u key b ltac:(apply Yav;[discriminate|exact Key])Bu)in Body.
change(Yc6 u key b)with(Yc6 s key b)in Body.
destruct(Yc6 s key b)as[[|]|]eqn:Bit.
+ exists true;split;[reflexivity|];change(evaluate(Assign Local(strlit "n")(panLang.Load One(YGC(strlit "n")(n2w 16))),u)=(r,z))in Body;
pose proof(Ybz5 _ _ u z _ r(Yar9 u nodes i 16 _ h N J Vh Dh)Body Repeats)as ->;apply YbOn;discriminate.
+ exists false;split;[reflexivity|];change(evaluate(Assign Local(strlit "n")(panLang.Load One(YGC(strlit "n")(n2w 8))),u)=(r,z))in Body;
pose proof(Ybz5 _ _ u z _ r(Yar9 u nodes i 8 _ l N J Vl Dl)Body Repeats)as ->;apply YbOn;discriminate.
+ injection Body as <- <-;discriminate Repeats.
Qed.
End QcTc.

Module Q66.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QbRF.
Import Qk3 QcTc QOt QiL.
Definition YwD {F} (s:state 64 F)nodes key(tag:word 64->word 64)i:=
option_map(fun bit:bool=>YjY s nodes i(if bit then 16 else 8))(Yc6 s key(tag i)).
Inductive lookup_path(next:word 64->option(word 64))(stop:word 64->Prop):word 64->word 64->Prop:=
| path_end i:stop i ->lookup_path next stop i i
| path_edge i c leaf:~stop i ->next i=Some c ->lookup_path next stop c leaf ->lookup_path next stop i leaf.
Lemma YkVJ {F} (s t:state 64 F)nodes bits live tag key i next:
Yqv s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->
Ya s(strlit "n")i ->live i ->Ya s(strlit "key")key ->YwD s nodes key tag=next ->
evaluate(Yzz,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf /\live leaf /\
lookup_path next(fun j=>j=n2w 0 \/tag j=bits)i leaf.
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Key Next Run.
change Yzz with(While(YAG(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YAG eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;injection Run as <-;exists i;split;[exact I|split;[exact Live|constructor;auto]]. }
assert(NZ:i<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
assert(Move:YmW res=true ->evaluate(Yzz,u)=(None,t) ->
exists leaf,Ya t(strlit "n")leaf /\live leaf /\lookup_path next(fun j=>j=n2w 0 \/tag j=bits)i leaf).
{ intros Rep Tail;destruct(O _ Live)as(Tag & _ & Edges);destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(Ya5P(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff & _);contradiction.
- destruct(Edges Ne)as(l & h & L & H & VL & VH & _).
destruct(YkVB(dec_clock s)u nodes i bits(tag i)l h key res Key B I K Tag ltac:(auto)E Rep)as(_ & bit & Bit & State).
set(c:=if bit then h else l);assert(VC:live c)by(unfold c;destruct bit;assumption).
assert(Edge:next i=Some c).
{ rewrite <-Next;unfold YwD;change(Yc6(dec_clock s)key(tag i))with(Yc6 s key(tag i))in Bit;rewrite Bit.
unfold c,YjY;destruct bit;cbn[option_map];[rewrite(proj1 H)|rewrite(proj1 L)];reflexivity. }
subst u;destruct(IH _ Step _ c eq_refl O ltac:(apply Yav;[discriminate|exact B])
ltac:(apply Yav;[discriminate|exact K])(YaS _ _ _)VC ltac:(apply Yav;[discriminate|exact Key])Next Tail)
as(leaf & Fn & Good & Path);exists leaf;split;[exact Fn|split;[exact Good|eapply path_edge;[tauto|exact Edge|exact Path]]]. }
destruct res as[r|];[destruct r|];try discriminate Run;try solve[exact(Move eq_refl Run)].
injection Run as <-;exists i;split;[unfold Ya;rewrite(YcVY _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|apply path_end;right;exact(YdkI(dec_clock s)u nodes i bits(tag i)B I K(proj1(O _ Live))E)]].
Qed.
End Q66.

Module QcpG.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.

Import QaGq QcBQ Qk3.
Lemma YkVC {F} (s t:state 64 F)nodes i d b l h key r :
Ya s(strlit "key")key ->
Ya s(strlit "nodes")nodes -> Ya s(strlit "n")i -> Ya s(strlit "d")d ->
Ykm s nodes i 24 b -> (w2n b<w2n d -> Ykm s nodes i 8 l /\ Ykm s nodes i 16 h) ->
evaluate(YHJ,s)=(r,t) -> YmW r=true ->
w2n b<w2n d /\
exists bit:bool,Yc6 s key b=Some bit /\ t=set_var(strlit "n")(ValWord(if bit then h else l))(set_var(strlit "p")(ValWord i)s).
Proof.
intros Key B I D(V & Dom)Links E Repeats.
pose proof(Yar9 s nodes i 24 _ b B I V Dom)as Read.
let literal:=eval cbv[YHJ YrD Ybs7 site Yh guestFn_htab_set panLang.body]in YHJ in change YHJ with literal in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YGC in Read;rewrite Read in E.
destruct(bool_decide _)in E;[|injection E as <- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in *;destruct(evaluate(Seq p q,inner))as[out z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Bi:Ya inner(strlit "b")b)by apply YaS.
assert(Di:Ya inner(strlit "d")d)by(apply Yav;[discriminate|exact D]).
fold YcIE in Body;rewrite(Yecy _ _ _ Bi Di)in Body.
destruct(N.ltb_spec(w2n b) (w2n d))as[Lower|Stop].
all:cbn[ValWord]in Body.
2:{ change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;injection Body as <- <-;discriminate Repeats. }
split;[exact Lower|];destruct(Links Lower)as[(Vl & Dl)(Vh & Dh)].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Ii:Ya inner(strlit "n")i)by(apply Yav;[discriminate|exact I]).
rewrite Ii in Body;destruct(is_valid_value _ _ _ _)in Body;[|injection Body as <- <-;discriminate Repeats].
set(child:=set_var(strlit "p") (ValWord i)inner).
change(set_kvar Local(strlit "p") (ValWord i)inner)with child in Body.
assert(N:Ya child(strlit "nodes")nodes)by(apply Yav;[discriminate|apply Yav;[discriminate|exact B]]).
assert(J:Ya child(strlit "n")i)by(apply Yav;[discriminate|exact Ii]).
rewrite(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
lazymatch type of Body with context[eval ?st ?g]=>change g with YcVt in Body end.
assert(CKey:Ya child(strlit "key")key)by(apply Yav;[discriminate|apply Yav;[discriminate|exact Key]]).
assert(Cb:Ya child(strlit "b")b)by(apply Yav;[discriminate|exact Bi]).
rewrite(YeDB child key b CKey Cb)in Body;change(Yc6 child key b)with(Yc6 s key b)in Body.
destruct(Yc6 s key b)as[[|]|]eqn:Bit.
- exists true;split;[reflexivity|];pose proof(Ybz5 _ _ child z _ r(Yar9 child nodes i 16 _ h N J Vh Dh)Body Repeats)as ->;apply Yczg;discriminate.
- exists false;split;[reflexivity|];pose proof(Ybz5 _ _ child z _ r(Yar9 child nodes i 8 _ l N J Vl Dl)Body Repeats)as ->;apply Yczg;discriminate.
- injection Body as <- <-;discriminate Repeats.
Qed.
End QcpG.

Module QcBR.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QMh.
Import QcfL.
Import Q66 QcpG QiL Qk3.
Theorem Yjgj {F} (s t:state 64 F)nodes key i leaf bits live tag d:
Yqv s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "key")key ->Ya s(strlit "n")i ->Ya s(strlit "d")d ->
w2n d<=w2n bits ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(YrD,s)=(None,t) ->
exists atnode,Ya t(strlit "n")atnode /\live atnode /\w2n d<=w2n(tag atnode) /\
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf.
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i -> Tree NZ Live B Key I D Cut Path Run.
rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YAG eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run;destruct(bool_decide(i=n2w 0))eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run;destruct(clock s=?0)eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(YHJ,dec_clock s))as[rr u]eqn:E in Run.
destruct(Tree i Live)as(Tag & Width & Children).
assert(Move:YmW rr=true ->evaluate(YrD,u)=(None,t) ->
exists atnode,Ya t(strlit "n")atnode /\live atnode /\w2n d<=w2n(tag atnode) /\
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf).
{ intros Rep Tail;destruct(decide(tag i=bits))as[End|More].
- exfalso;destruct(YaWf(dec_clock s)u nodes i d(tag i)i i rr B I D Tag ltac:(rewrite End;lia)E Rep)as(Lt & _);rewrite End in Lt;lia.
- destruct(Children More)as(l & h & L & H & VL & VH & _).
destruct(YkVC(dec_clock s)u nodes i d(tag i)l h key rr Key B I D Tag ltac:(auto)E Rep)as(_ & bit & Bit & State).
set(c:=if bit then h else l);assert(VC:live c)by(unfold c;destruct bit;assumption).
assert(Edge:YwD s nodes key tag i=Some c).
{ unfold YwD;change(Yc6(dec_clock s)key(tag i))with(Yc6 s key(tag i))in Bit;rewrite Bit.
unfold c,YjY;destruct bit;cbn[option_map];[rewrite(proj1 H)|rewrite(proj1 L)];reflexivity. }
assert(Suffix:lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)c leaf).
{ inversion Path as[idx Stop|idx child last Internal Selected Rest];subst.
- destruct Stop as[Stop|Stop];[exact(False_ind _(NZ _ Live Stop))|contradiction].
- rewrite Edge in Selected;injection Selected as <-;exact Rest. }
pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[clock dec_clock set_clock]in Cl.
assert(Step:clock u<clock s)by lia;subst u.
exact(IH _ Step _ c eq_refl Tree NZ VC ltac:(repeat(apply Yav;[discriminate|]);exact B)
ltac:(repeat(apply Yav;[discriminate|]);exact Key)(YaS _ _ _)
ltac:(repeat(apply Yav;[discriminate|]);exact D)Cut Suffix Tail). }
destruct rr as[[]|];try discriminate Run;try solve[apply Move;[reflexivity|exact Run]].
injection Run as <-;exists i;split;[unfold Ya;rewrite(Ybs6 _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|split;[exact(Yfxr(dec_clock s)u nodes i d(tag i)B I D Tag E)|exact Path]]].
Qed.
End QcBR.

Module Q3Z.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QMh.
Import QcfL.
Import Q66 QcpG QiL Qk3.
Import QcBR.
Inductive child_path(field:word 64->N->word 64) (tag:word 64->word 64)(bits:word 64):word 64->word 64->Prop:=
| below_self i:child_path field tag bits i i
| below_child i(side:bool)c leaf:tag i<>bits ->field i(if side then 16 else 8)=c ->
child_path field tag bits c leaf ->child_path field tag bits i leaf.
Definition below {F} (s:state 64 F)nodes:=child_path(YjY s nodes).
Lemma YgZb {F} (s:state 64 F)nodes key tag bits i leaf:
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->below s nodes tag bits i leaf.
Proof.
intro Path;induction Path as[i Stop|i c leaf Internal Selected Path IH];[apply below_self|].
unfold YwD in Selected;destruct(Yc6 s key(tag i))as[side|];[|discriminate Selected].
injection Selected as <-;eapply below_child;[intro E;apply Internal;right;exact E|reflexivity|exact IH].
Qed.
Definition YMv {F} (s:state 64 F)nodes(live:word 64->Prop)(tag stored:word 64->word 64)bits:=
forall i(side:bool)leaf,live i ->tag i<>bits ->tag leaf=bits ->
below s nodes tag bits(YjY s nodes i(if side then 16 else 8))leaf ->
Yc6 s(stored leaf)(tag i)=Some side.
Theorem Ylps {F} (s t:state 64 F)nodes key i leaf bits live tag stored d:
Yqv s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "key")key ->Ya s(strlit "n")i ->Ya s(strlit "d")d ->
w2n d<w2n bits ->tag leaf=bits ->YMv s nodes live tag stored bits ->
Yc6 s key d<>Yc6 s(stored leaf)d ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(YrD,s)=(None,t) ->
exists cut,Ya t(strlit "n")cut /\live cut /\ w2n d<w2n(tag cut) /\below s nodes tag bits cut leaf.
Proof.
intros O NZ Live B Key I D Width Leaf Partition Diff Path Run.
destruct(Yjgj s t nodes key i leaf bits live tag d O NZ Live B Key I D ltac:(lia)Path Run)
as(cut & C & V & Bound & Suffix).
exists cut;split;[exact C|split;[exact V|split;[|eapply YgZb;exact Suffix]]].
destruct(N.eq_dec(w2n d)(w2n(tag cut)))as[Eq|];[|lia].
assert(EqW:d=tag cut)by(rewrite <-(n2w_w2n d),<-(n2w_w2n(tag cut)),Eq;reflexivity).
assert(Internal:tag cut<>bits)by(intro E;rewrite E in Eq;lia).
exfalso;apply Diff;rewrite EqW.
inversion Suffix as[idx Stop|idx c last NStop Selected Rest];subst.
- destruct Stop as[Z|End];[contradiction(NZ _ V Z)|contradiction].
- unfold YwD in Selected;destruct(Yc6 s key(tag cut))as[side|]eqn:Q;[|discriminate Selected].
injection Selected as <-;symmetry;eapply Partition;[exact V|exact Internal|reflexivity|eapply YgZb;exact Rest].
Qed.
End Q3Z.

Module Qabc.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QYM QMh QX4 QvE QaX Qav Qac.
Import QYB Q3Z Qk3 Q66.
Theorem Yawj {F} (s t:state 64 F)tail nodes root bits live tag d key stored leaf ret :
(forall i,live i ->i<>n2w 0) -> Yqv s nodes bits live tag -> live root -> Ya s(strlit "d")d -> w2n d<w2n bits ->
Ya s(strlit "key")key ->tag leaf=bits ->YMv s nodes live tag stored bits ->
Yc6 s key d<>Yc6 s(stored leaf)d ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
eval s(Ywq 40)=Some(ValWord nodes) -> eval s(Ywq 56)=Some(ValWord root) ->
evaluate(YG9 tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,(exists i p,Ya u(strlit "n")i /\live i /\Ya u(strlit "p")p /\
insertion_parent live tag(YlN s nodes)root d p i /\w2n d<w2n(tag i) /\below s nodes tag bits i leaf) /\ Yl u=Yl s /\
(forall key,walk_preserves key YrD=true -> key<>strlit "nodes" -> key<>strlit "n" -> key<>strlit "p" ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ Yl fin=Yl t.
Proof.
intros NZ O Live D Cut Key Leaf Partition Dist Path Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
change(eval s(Ywq 40)=Some v)in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i & fin & Read & E & ->).
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Ywq 56)=eval s(Ywq 56))by
(unfold Ywq;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set(entry:=YabW s nodes root)in *.
destruct(Ydl _ _ _ _ _(@YbIv F)E)as(u & Loop & Tail).
exists u,fin;split.
- assert(Ns:Ya entry(strlit "nodes")nodes)by(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(De:Ya entry(strlit "d")d)by(repeat(apply Yav;[discriminate|]);exact D).
assert(Ke:Ya entry(strlit "key")key)by(repeat(apply Yav;[discriminate|]);exact Key).
destruct(YhOO entry u nodes root d bits live tag(YlN s nodes)NZ O
ltac:(intros par i _ _ Edge;exact Edge)Ns De ltac:(lia)
ltac:(exists root,(n2w 0);split;[apply YaS|split;[exact Live|split;[apply Yav;[discriminate|apply YaS]|left;auto]]])Loop)
as(i & p & I & Li & P & Parent & Bound).
destruct(Ylps entry u nodes key root leaf bits live tag stored d O NZ Live Ns Ke(YaS _ _ _)De Cut Leaf Partition Dist Path Loop)
as(j & J & Lj & Strict & Below).
unfold Ya in I,J;rewrite I in J;injection J as <-;exists i,p;auto 8.
- pose proof(proj1(Y6X(strlit "t")YrD eq_refl entry u _ Loop)I)as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros name Safe Ns N P;pose proof(proj1(Y6X name YrD Safe entry u _ Loop)I)as Keep.
pose proof(f_equal snd Keep)as K;change(FLOOKUP(locals u)name=FLOOKUP(locals entry)name)in K.
rewrite K;unfold entry,YabW;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qabc.

Module QbIS.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QMh QX4 QvE QaX Qac Qav.
Lemma Yjgr {F} (s t:state 64 F)nodes idx d tag p:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "p")p ->Ya s(strlit "d")d ->
Ykm s nodes idx 24 tag ->w2n d<=w2n tag ->evaluate(YrD,s)=(None,t) ->
Ya t(strlit "n")idx /\Ya t(strlit "p")p.
Proof.
intros B I P D Tag Cut Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YAG(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run;
destruct(negb _)in Run;[|injection Run as <-;auto].
destruct(clock s=?0)in Run;[discriminate Run|];destruct(evaluate(YHJ,dec_clock s))as[res u]eqn:E in Run.
assert(No:YmW res=true ->False).
{ intro Rep;destruct(YaWf(dec_clock s)u nodes idx d tag idx idx res B I D Tag ltac:(lia)E Rep)as(Below & _);lia. }
destruct res as[[]|];try discriminate Run;try solve[exfalso;apply No;reflexivity].
injection Run as <-;unfold Ya;split;
[rewrite(Ybs6 _ _(strlit "n")ltac:(discriminate)E);exact I|rewrite(Ybs6 _ _(strlit "p")ltac:(discriminate)E);exact P].
Qed.
Theorem Ylxo {F} (s t:state 64 F)tail nodes root tag d ret:
Ykm s nodes root 24 tag ->Ya s(strlit "d")d ->w2n d<=w2n tag ->
eval s(Ywq 40)=Some(ValWord nodes) ->eval s(Ywq 56)=Some(ValWord root) ->
evaluate(YG9 tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,Ya u(strlit "n")root /\Ya u(strlit "p")(n2w 0) /\Yl u=Yl s /\
(forall key,walk_preserves key YrD=true ->key<>strlit "nodes" ->key<>strlit "n" ->key<>strlit "p" ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\Yl fin=Yl t.
Proof.
intros Tag D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
change(eval s(Ywq 40)=Some v)in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i & fin & Read & E & ->).
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Ywq 56)=eval s(Ywq 56))by
(unfold Ywq;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set(entry:=YabW s nodes root)in *.
destruct(Ydl _ _ _ _ _(@YbIv F)E)as(u & Loop & Tail).
destruct(Yjgr entry u nodes root d tag(n2w 0)ltac:(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|apply YaS])ltac:(repeat(apply Yav;[discriminate|]);exact D)Tag Cut Loop)as(N & P).
exists u,fin;split;[exact N|split;[exact P|]].
pose proof(proj1(Y6X(strlit "t")YrD eq_refl entry u _ Loop)I)as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns ND PD;pose proof(proj1(Y6X key YrD Safe entry u _ Loop)I)as Keep.
pose proof(f_equal snd Keep)as K;change(FLOOKUP(locals u)key=FLOOKUP(locals entry)key)in K.
rewrite K;unfold entry,YabW;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QbIS.

Module QcTd.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Import QbMR Qac Qa6t QbkQ.
Lemma Yldq {F} (s t:state 64 F)a b i:
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "i")(n2w i) ->
evaluate(YFh,s)=(None,t) ->Yg7 s(a+n2w i)%w=Yg7 s(b+n2w i)%w.
Proof.
intros A B I Body;pose proof Body as Run;rewrite diff_structure in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & fin & Read & _).
destruct(YfPG s a b i v A B I Read)as(x & y & X & Y & ->).
rewrite X,Y;destruct(decide(x=y))as[->|D];[reflexivity|exfalso].
exact(Yeov s t _(Ydlj x y D)Read Body).
Qed.
Lemma Yf0g {F} (s t:state 64 F)addr:Yl s=Yl t ->Yg7 s addr=Yg7 t addr.
Proof. intro Fr;unfold Yg7;f_equal;[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)]. Qed.
Definition YfYW {F} (s:state 64 F)a b size(v:panSem.v 64):=
exists i j x y,i<size /\ j<8 /\ Yg7 s(a+n2w i)%w=Some x /\Yg7 s(b+n2w i)%w=Some y /\
v=ValWord(n2w(i*8+j)) /\ Y7n(w2n x)j<>Y7n(w2n y)j /\
(forall k,k<j ->Y7n(w2n x)k=Y7n(w2n y)k) /\
(forall k,k<i ->Yg7 s(a+n2w k)%w=Yg7 s(b+n2w k)%w).
Lemma Yk1m {F} (base s t:state 64 F)a b i size ret:
code s=Yi ->Yl s=Yl base ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
i<=size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len")i size ->
(forall k,k<i ->Yg7 base(a+n2w k)%w=Yg7 base(b+n2w k)%w) ->
evaluate(While Y7F YFh,s)=(Some(panSem.Return ret),t) ->YfYW base a b size ret.
Proof.
remember(clock s)as fuel;revert s Heqfuel i;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> i Code Frame A B Bound Fit(I & L)Prefix Run.
assert(G:eval s Y7F=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn[Y7F local_arg eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;destruct(N.ltb_spec i size)as[Go|Stop];[|discriminate Run].
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(YbFD(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl
(Ybna(strlit "i")YazA 1 eq_refl) (dec_clock s)_ I)as Inc.
destruct(evaluate(YFh,dec_clock s))as[[rr|]u]eqn:Body;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as -> _;destruct(YkPu(dec_clock s)u a b i ret A B I Body)as(x & y & j & X & Y & J & V & D & Earlier).
exists i,j,x,y;assert(Eq:forall addr,Yg7 s addr=Yg7 base addr)by
(intro addr;unfold Yg7;f_equal;[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)]).
change(Yg7 s(a+n2w i)%w=Some x)in X;change(Yg7 s(b+n2w i)%w=Some y)in Y;rewrite Eq in X,Y;repeat split;assumption.
- pose proof(@YBX F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)YFh eq_refl(dec_clock s)u _ Code Body)as Fu.
pose proof(evaluate_clock _ _ _ _ Body)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Inc.
assert(Extended:forall k,k<i+1 ->Yg7 base(a+n2w k)%w=Yg7 base(b+n2w k)%w).
{ intros k K;destruct(N.eq_dec k i)as[->|];[|apply Prefix;lia].
rewrite <-!(Yf0g(dec_clock s)base _ Frame);exact(Yldq(dec_clock s)u a b i A B I Body). }
apply(IH(clock u)ltac:(lia)u eq_refl(i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body)Code) (eq_trans Fu Frame));
try lia;try exact Extended;try exact Run;unfold cursor,Ya in *;try split;try exact Inc;
first[rewrite(Ybl(strlit "a")YFh eq_refl _ _ _ Body Logic.I);exact A
|rewrite(Ybl(strlit "b")YFh eq_refl _ _ _ Body Logic.I);exact B
|rewrite(Ybl(strlit "key_len")YFh eq_refl _ _ _ Body Logic.I);exact L].
Qed.
Theorem Yit5 {F} (s t:state 64 F)a b hit size ret:
code s=Yi ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->hit<size ->Ydli s a b hit ->
Ya s(strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(Yh guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
YfYW s a b size ret.
Proof.
intros Code A B Hit Witness L Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & u & [= <-] & Body & _).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in *.
assert(Cur:cursor entry(strlit "i") (strlit "key_len")0 size)by
(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq(While Y7F YFh) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(While Y7F YFh,entry))as[[o|]v]eqn:Loop.
- injection Body as -> _;eapply(Yk1m s entry v a b 0 size _ Code eq_refl);[apply Yav;[discriminate|exact A]|apply Yav;[discriminate|exact B]|lia|lia|exact Cur|intros;lia|exact Loop].
- exfalso;eapply(YfPI s entry v a b 0 hit size Code eq_refl Witness);[apply Yav;[discriminate|exact A]|apply Yav;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
End QcTd.

Module QcpH.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX.
Import QMh QX4 QgP.

Import QbvL.
Import QaJy QayG QGK QvE QaoU QmM QZn Qac QaP.
Import QbmK QaZF QbkQ QbbH.
Import QaXD Qa6t Qjd.
Import QcTd Qk3.
Lemma Ykd6 {F} (s t:state 64 F)tail a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->size*8<dimword 64 ->Y5o s a b size ->
evaluate(YcQC tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8 /\ Yc6 s a d<>Yc6 s b d /\
(exists side:bool,Yc6 s b d=Some side /\Yc6 s a d=Some(negb side)) /\
(forall q,w2n q<w2n d ->Yc6 s a q=Yc6 s b q) /\
evaluate(tail,set_clock fuel(set_var(strlit "d")(ValWord d)s))=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin.
Proof.
intros M B A Len Fit D Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b))in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite B,A,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1 database_declarations)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct D as(j & x & y & Small & X & Y & Diff).
destruct(Yit5 entry z b a j size val(proj1 M)eq_refl eq_refl Small
(YgpE entry b a j y x Y X ltac:(congruence))eq_refl Fit Call)
as(i & k & u & w & Inside & K & U & W & -> & Dist & Earlier & Bytes).
set(d:=n2w(i*8+k):word 64)in *.
assert(Whole:w2n d=i*8+k)by(unfold d;rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Bit:Yc6 s a d<>Yc6 s b d).
{ unfold Yc6;rewrite Whole;replace((i*8+k)/8)with i by(apply N.div_unique with k;lia).
replace((i*8+k)mod 8)with k by(apply N.mod_unique with i;lia).
change(Yg7 s(b+n2w i)%w=Some u)in U;change(Yg7 s(a+n2w i)%w=Some w)in W;
rewrite U,W;cbn;congruence. }
assert(Sides:exists side:bool,Yc6 s b d=Some side /\Yc6 s a d=Some(negb side)).
{ exists(Y7n(w2n u)k);unfold Yc6;rewrite Whole;replace((i*8+k)/8)with i by(apply N.div_unique with k;lia);
replace((i*8+k)mod 8)with k by(apply N.mod_unique with i;lia).
change(Yg7 s(b+n2w i)%w=Some u)in U;change(Yg7 s(a+n2w i)%w=Some w)in W;rewrite U,W;cbn[option_map].
destruct(Y7n(w2n u)k),(Y7n(w2n w)k);intuition congruence. }
assert(Prefix:forall q,w2n q<w2n d ->Yc6 s a q=Yc6 s b q).
{ intros q Low;rewrite Whole in Low;pose proof(N.div_mod(w2n q)8 ltac:(discriminate))as Decomp;
pose proof(N.mod_lt(w2n q)8 ltac:(discriminate))as SmallBit.
unfold Yc6;destruct(N.eq_dec(w2n q/8)i)as[EqI|Ne].
- rewrite EqI;change(Yg7 s(b+n2w i)%w=Some u)in U;change(Yg7 s(a+n2w i)%w=Some w)in W;
rewrite W,U;cbn[option_map];f_equal;symmetry;apply Earlier;lia.
- specialize(Bytes(w2n q/8)ltac:(lia));change(Yg7 s(b+n2w(w2n q/8))%w=Yg7 s(a+n2w(w2n q/8))%w)in Bytes;rewrite Bytes;reflexivity. }
pose proof(@YBX F _(fun w=>w) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_htab_first_diff)eq_refl entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s))by(apply YaYU;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite <-Eq;split;[lia|auto 8].
Qed.
End QcpH.

Module Q8k.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX.
Import QgP.

Import QbvL.
Import QaJy QayG QGK QaoU QmM QZn Qac QaP.
Import QbmK QaZF QbkQ QbbH.
Import QaXD Qa6t Qjd.
Import Qabc Q3Z Q66 Qk3 QYB QYM QvE QX4 QMh.
Import QcpH.
Definition YRa {F} (s:state 64 F)nodes live tag stored bits:=
forall i x y,live i ->tag x=bits ->tag y=bits ->
below s nodes tag bits i x ->below s nodes tag bits i y ->
forall q,w2n q<w2n(tag i) ->Yc6 s(stored x)q=Yc6 s(stored y)q.
End Q8k.

Module QcfM.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2w QbRH QnG QaP.
Definition Yc96 k:exp 64:=Op Add([Var Local(strlit "src");Var Local(strlit "i")]++
if k=?0 then[]else[Const(n2w k)]).
Lemma Yg8W {F} (s:state 64 F)dst x k :
Ya s(strlit "src")dst -> Ya s(strlit "i") (n2w x) ->
eval s(Yc96 k)=Some(ValWord(dst+n2w(x+k))%w).
Proof.
intros D X;unfold Yc96;destruct(N.eqb_spec k 0)as[->|Nz];cbn[eval extra.OPT_MMAP app];rewrite D,X.
- change(Some(ValWord(dst+(n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(x+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(dst+(n2w x+(n2w k+n2w 0)))%w)=Some(ValWord(dst+n2w(x+k))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint byte_copy_block(remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(StoreByte(YaNd offset)(LoadByte(Yc96 offset)))(byte_copy_block n(offset+1)step)
end.
Lemma YkWY {F} count k step(initial s t:state 64 F)dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i+k+N.of_nat count<=size ->Q2w.copy_prefix initial s dst src(i+k) ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->Ya s(strlit "i")(n2w i) ->
evaluate(byte_copy_block count k step,s)=(None,t) ->
Q2w.copy_prefix initial t dst src(i+k+N.of_nat count).
Proof.
revert s k;induction count as[|count IH];intros s k D S Sep Bound Prefix DB SB I Run.
- cbn[byte_copy_block]in Run;destruct(YcU _ _ _ _ Run)as(val & Eq & ->);rewrite N.add_0_r;exact Prefix.
- cbn[byte_copy_block]in Run;destruct(Ya3 _ _ _ _ Run)as(u & Store & Tail).
assert(Next:Q2w.copy_prefix initial u dst src((i+k)+1)).
{ eapply(YhyG initial s u dst src size(i+k));[exact D|exact S|exact Sep|lia|exact Prefix|
exact(YbcY _ _ _ _ DB I)|exact(Yg8W _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,Ya s key val ->Ya u key val).
{ intros key val Value;pose proof Store as St;rewrite evaluate_eqn in St;cbn[evaluate_body]in St;
destruct(eval s(YaNd k))as[[[addr]| | ]|];try discriminate St;
destruct(eval s(LoadByte(Yc96 k)))as[[[w]| | ]|];try discriminate St;
destruct(mem_store_byte _ _ _ _ _);[|discriminate St];injection St as <-;exact Value. }
replace(i+k+N.of_nat(Datatypes.S count))with(i+(k+1)+N.of_nat count)by lia.
apply(IH u(k+1)D S Sep ltac:(lia));[replace(i+(k+1))with(i+k+1)by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End QcfM.

Module QcBS.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2w QbRH QnG QaP.
Import QcfM.
Lemma Yfyh {F} (initial s t:state 64 F)dst src size i full count d:
d=N.of_nat count ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=byte_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
Q2w.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists j,j<=size /\size<j+d /\cursor t(strlit "i")(strlit "n")j size /\Ya t(strlit "dst")dst /\
Ya t(strlit "src")src /\Q2w.copy_prefix initial t dst src j.
Proof.
intros Size Pos Unit Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i)as remaining;revert i Heqremaining s;induction remaining as[rem IH]using(well_founded_induction N.lt_wf_0).
intros i -> s Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite(YXf _ _ _ _ full i size Cur Bound Fit Unit)in Run.
destruct(N.leb_spec(i+d)size)as[Go|Stop].
2:{ injection Run as <-;exists i;auto 8 with arith. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yapp p(dec_clock s)Ordinary)as R;rewrite Body in R;destruct r;contradiction || discriminate Run. }
destruct Cur as(I & N);pose proof(YkWY count 0 d initial(dec_clock s)u dst src i size D S Sep ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix)DB SB I Body)as New;rewrite N.add_0_r,<-Size in New.
pose proof(Yor _ _ _ Step(dec_clock s)_ I)as I';rewrite Body in I';cbn[Yuo]in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->Ya s key w ->Ya u key w).
{ intros k w C V;pose proof(Yor _ _ _ C(dec_clock s)_ V)as Q;rewrite Body in Q;cbn[Yuo]in Q;rewrite(proj1 WORD_ADD_0)in Q;exact Q. }
exact(IH(size-(i+d))ltac:(lia) (i+d)eq_refl u Go(conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB)New Run).
Qed.
End QcBS.

Module QcTe.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2w QbRH QnG QaP.
Import QcfM.
Import QcBS.
Definition YdF3:=match Yh guestFn_memcpy with Dec _ _ _(Seq _ rest)=>rest|_=>panLang.Skip end.
Theorem YgWv {F} (initial s t:state 64 F)dst src size i ret:
size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
Q2w.copy_prefix initial s dst src i ->evaluate(YdF3,s)=(Some(panSem.Return ret),t) ->
Q2w.copy_prefix initial t dst src size.
Proof.
intros Fit D S Sep Bound Cur DB SB Prefix Run.
set(loop:=fun n d full=>While(chunk_guard(strlit "i")(strlit "n")d full)(byte_copy_block n 0 d)).
change(evaluate(Seq(loop 8%nat 8 true)(Seq(loop 1%nat 1 false)(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ydl _ _ _ _ _(YaUc _(byte_copy_block 8 0 8)eq_refl)Run)as(u & Eight & More).
destruct(Ydl _ _ _ _ _(YaUc _(byte_copy_block 1 0 1)eq_refl)More)as(v & One & End).
destruct(Yfyh initial s u dst src size i true 8 8 eq_refl ltac:(lia)ltac:(discriminate)Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl Bound Cur DB SB Prefix Eight)as(j & J & Rest & C & DU & SU & P).
destruct(Yfyh initial u v dst src size j false 1 1 eq_refl ltac:(lia)ltac:(auto)ltac:(lia)D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl J C DU SU P One)as(k & K & Last & _ & _ & _ & Copy).
assert(k=size)by lia;subst k;rewrite(YoG _ _ _ End);exact Copy.
Qed.
End QcTe.

Module Qdil.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2w QbRH QnG QaP.
Import QcfM.
Import QcBS.
Import QcTe Qbd Qjd Qk3.
Definition YbC8(dst src:word 64):=word_and(word_or dst src)(n2w 7)=n2w 0.
Definition Ycss:=match Yh guestFn_memcpy with Dec _ _ _(Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0)end.
Lemma Ygod {F} (s:state 64 F)dst src:Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
eval s Ycss=Some(ValWord(if bool_decide(YbC8 dst src)then(n2w 1:word 64)else n2w 0)).
Proof.
intros D S;let literal:=eval cbv[Ycss Yh guestFn_memcpy panLang.body]in Ycss in change Ycss with literal.
cbn[eval extra.OPT_MMAP];rewrite D,S;unfold YbC8.
change(Some(ValWord(if bool_decide(word_and(word_or dst(word_or src(n2w 0)))(word_and(n2w 7)word_T)=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(if bool_decide(word_and(word_or dst src)(n2w 7)=n2w 0)then(n2w 1:word 64)else n2w 0))).
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
assert(Eq:word_or src(n2w 0)=src)by(unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity).
rewrite Eq;reflexivity.
Qed.
Theorem YlE3 {F} (s t:state 64 F)dst src size ret:
~YbC8 dst src ->size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->Ya s(strlit "n")(n2w size) ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Q2w.copy_prefix s t dst src size.
Proof.
intros Mis Fit D S Sep DB SB Len Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(zero & last & [= <-] & R & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
change(evaluate(Seq(If Ycss(match Yh guestFn_memcpy with Dec _ _ _(Seq(If _ p _)_)=>p|_=>panLang.Skip end)panLang.Skip)YdF3,entry)=(Some(panSem.Return ret),last))in R.
assert(DE:Ya entry(strlit "dst")dst)by(apply Yav;[discriminate|exact DB]).
assert(SE:Ya entry(strlit "src")src)by(apply Yav;[discriminate|exact SB]).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R;
rewrite(Ygod _ _ _ DE SE)in R.
assert(Z:bool_decide(YbC8 dst src)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite Z in R;change(evaluate(YdF3,entry)=(Some(panSem.Return ret),last))in R.
assert(C:cursor entry(strlit "i")(strlit "n")0 size)by(split;[apply YaS|apply Yav;[discriminate|exact Len]]).
exact(YgWv s entry last dst src size 0 ret Fit D S Sep(N.le_0_l _)
C DE SE(YfHk s dst src)R).
Qed.
End Qdil.

Module Qdim.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Import QbMR Qac Qa6t QbkQ.
Import byte alignment.
Import QaZF QaF Q2w.
Lemma YlQN {F} (s t:state 64 F)de se dst src:
aligned 3 dst ->aligned 3 src ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->
(forall j,j<8 ->Yg7 t(byte_offset dst j)=Yg7 s(byte_offset src j)) /\
(forall a,byte_align a<>dst ->Yg7 t a=Yg7 s a).
Proof.
intros AD AS D S Run;destruct(memory s src)as[w]eqn:Cell.
assert(R:eval s(panLang.Load One se)=if classical_dec(pred_set.IN src(memaddrs s))then Some(ValWord w)else None).
{ cbn[eval];rewrite S;cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite Cell|];reflexivity. }
destruct(classical_dec(pred_set.IN src(memaddrs s)))as[Dom|Bad].
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite D,R in Run;discriminate Run. }
destruct(YbE _ _ _ _ _ _ D R Run)as(Dest & Hit & Miss).
destruct(evaluate_invariants _ _ _ _ Run)as(DM & _ & End & _).
split.
- intros j J;unfold byte_offset;rewrite(Ycfk t dst w j AD ltac:(rewrite DM;exact Dest)Hit J),(Ycfk s src w j AS Dom Cell J),End;reflexivity.
- intros a Away;unfold Yg7,mem_load_byte;rewrite Miss by exact Away;rewrite DM,End;reflexivity.
Qed.
End Qdim.

Module QcfN.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qjd.
Import QbIQ QbIR Qbd QaP.
Import QbMR Qac Qa6t QbkQ.
Import byte alignment.
Import QaZF QaF Q2w.
Import Qdim.
Lemma offset_add base i j:byte_offset(byte_offset base i)j=byte_offset base(i+j).
Proof. unfold byte_offset;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. Qed.
Lemma YhzL a base i: w2n base+i+8<=dimword 64 ->
byte_align a=byte_offset base i ->exists j,j<8 /\a=byte_offset base(i+j).
Proof.
intros Fit E;apply(f_equal w2n)in E;unfold byte_align in E;rewrite w2n_align,Yzo in E by lia.
change(w2n a/8*8=w2n base+i)in E.
exists(w2n a mod 8);pose proof(N.mod_lt(w2n a)8 ltac:(discriminate))as J;split;[exact J|].
apply word_eq_w2n;rewrite Yzo by lia;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));lia.
Qed.
Theorem YhyR {F} (initial s t:state 64 F)dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i+8<=size ->copy_prefix initial s dst src i ->
aligned 3(byte_offset dst i) ->aligned 3(byte_offset src i) ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->copy_prefix initial t dst src(i+8).
Proof.
intros D S Sep Room(Old & Else)AD AS DE SE Run.
destruct(YlQN _ _ _ _ _ _ AD AS DE SE Run)as(Lanes & Outside).
assert(Cell:forall a,byte_align a=byte_offset dst i ->exists j,j<8 /\a=byte_offset dst(i+j))
by(intros;apply YhzL;lia || assumption).
split.
- intros j J;destruct(N.lt_ge_cases j i)as[Before|After].
+ rewrite Outside;[apply Old;exact Before|intro E;destruct(Cell _ E)as(k & K & Eq);apply(f_equal w2n)in Eq;rewrite !Yzo in Eq by lia;lia].
+ assert(J':j=i+(j-i))by lia;pose proof(Lanes(j-i)ltac:(lia))as Lane;rewrite !offset_add,<-J' in Lane.
rewrite Lane;apply Else;intros k K Eq;apply(f_equal w2n)in Eq;rewrite !Yzo in Eq by lia;lia.
- intros a Away;rewrite Outside;[apply Else;intros k K;apply Away;lia|intro E;destruct(Cell _ E)as(k & K & Eq);apply(Away(i+k)ltac:(lia));exact Eq].
Qed.
End QcfN.

Module QbRI.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2w QbRH QnG QaP.
Import alignment.
Import QcfN QcfM QbMP.
Lemma Ycfl base j:aligned 3 base ->j mod 8=0 ->w2n base+j<dimword 64 ->aligned 3(byte_offset base j).
Proof. intros A J Fit;apply aligned_iff in A;apply aligned_iff;change(w2n base mod 8=0)in A;
change(w2n(byte_offset base j)mod 8=0);rewrite Yzo by exact Fit;rewrite N.Div0.add_mod,A,J;reflexivity. Qed.
Fixpoint word_copy_block(remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(Store(YaNd offset)(panLang.Load One(Yc96 offset)))(word_copy_block n(offset+8)step)
end.
Lemma YkXb {F} count k step(initial s t:state 64 F)dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
aligned 3 dst ->aligned 3 src ->(i+k)mod 8=0 ->i+k+8*N.of_nat count<=size ->Q2w.copy_prefix initial s dst src(i+k) ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->Ya s(strlit "i")(n2w i) ->
evaluate(word_copy_block count k step,s)=(None,t) ->
Q2w.copy_prefix initial t dst src(i+k+8*N.of_nat count).
Proof.
revert s k;induction count as[|count IH];intros s k D S Sep AD AS Off Bound Prefix DB SB I Run.
- cbn[word_copy_block]in Run;destruct(YcU _ _ _ _ Run)as(val & Eq & ->);change(Q2w.copy_prefix initial s dst src(i+k+0));rewrite N.add_0_r;exact Prefix.
- cbn[word_copy_block]in Run;destruct(Ya3 _ _ _ _ Run)as(u & Store & Tail).
assert(Next:Q2w.copy_prefix initial u dst src((i+k)+8)).
{ eapply(YhyR initial s u dst src size(i+k));[exact D|exact S|exact Sep|lia|exact Prefix|apply Ycfl;assumption || lia|apply Ycfl;assumption || lia|
exact(YbcY _ _ _ _ DB I)|exact(Yg8W _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,Ya s key val ->Ya u key val).
{ intros key val Value;unfold Ya;rewrite(proj1(Ybi _ _ _ _ Store));exact Value. }
replace(i+k+8*N.of_nat(Datatypes.S count))with(i+(k+8)+8*N.of_nat count)by lia.
apply(IH u(k+8)D S Sep AD AS ltac:(lia)ltac:(lia));[replace(i+(k+8))with(i+k+8)by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End QbRI.

Module Qdin.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2w QbRH QnG QaP.
Import QbRI.
Import alignment.
Lemma Yhrp {F} (initial s t:state 64 F)dst src size i count d:
d=8*N.of_nat count ->0<d ->aligned 3 dst ->aligned 3 src ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=word_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i mod 8=0 ->i<=size ->cursor s(strlit "i")(strlit "n")i size ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->
Q2w.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d true)p,s)=(None,t) ->
exists j,j mod 8=0 /\j<=size /\size<j+d /\cursor t(strlit "i")(strlit "n")j size /\Ya t(strlit "dst")dst /\
Ya t(strlit "src")src /\Q2w.copy_prefix initial t dst src j.
Proof.
intros Size Pos AD AS Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i)as remaining;revert i Heqremaining s;induction remaining as[rem IH]using(well_founded_induction N.lt_wf_0).
intros i -> s Off Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite(YXf _ _ _ _ true i size Cur Bound Fit ltac:(discriminate))in Run.
destruct(N.leb_spec(i+d)size)as[Go|Stop].
2:{ injection Run as <-;exists i;split;[exact Off|auto 8 with arith]. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yapp p(dec_clock s)Ordinary)as R;rewrite Body in R;destruct r;contradiction || discriminate Run. }
destruct Cur as(I & N);pose proof(YkXb count 0 d initial(dec_clock s)u dst src i size D S Sep AD AS ltac:(rewrite N.add_0_r;exact Off)ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix)DB SB I Body)as New;rewrite N.add_0_r,<-Size in New.
pose proof(Yor _ _ _ Step(dec_clock s)_ I)as I';rewrite Body in I';cbn[Yuo]in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->Ya s key w ->Ya u key w).
{ intros k w C V;pose proof(Yor _ _ _ C(dec_clock s)_ V)as Q;rewrite Body in Q;cbn[Yuo]in Q;rewrite(proj1 WORD_ADD_0)in Q;exact Q. }
exact(IH(size-(i+d))ltac:(lia) (i+d)eq_refl u ltac:(lia)Go(conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB)New Run).
Qed.
End Qdin.

Module Qdio.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2w QbRH QnG QaP.
Import QcfM.
Import QcBS.
Import QcTe Qbd Qjd Qk3.
Import alignment.
Import Qdil Qdin QbRI QmJ.
Lemma YhzM dst src:YbC8 dst src ->aligned 3 dst /\aligned 3 src.
Proof.
unfold YbC8;rewrite WORD_RIGHT_AND_OVER_OR;intro H;destruct(YbSQ _ _ H)as(L & R).
assert(A:forall x:word 64,word_and x(n2w 7)=n2w 0 ->aligned 3 x).
{ intros x E;apply aligned_iff;change(w2n x mod 8=0);unfold word_and in E;
change(w2n(n2w 7:word 64))with(N.ones 3)in E;rewrite N.land_ones in E;apply(f_equal w2n)in E;rewrite w2n_n2w in E;
change((w2n x mod 8)mod dimword 64=0)in E;rewrite N.mod_small in E;[exact E|pose proof(N.mod_lt(w2n x)8 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia]. }
split;auto.
Qed.
Theorem YjEt {F} (s t:state 64 F)dst src size ret:
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->Ya s(strlit "n")(n2w size) ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Q2w.copy_prefix s t dst src size.
Proof.
intros Fit D S Sep DB SB Len Run;destruct(decide(YbC8 dst src))as[Align|Mis].
2:{ exact(YlE3 s t dst src size ret Mis ltac:(lia)D S Sep DB SB Len Run). }
destruct(YhzM _ _ Align)as(AD & AS).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(zero & last & [= <-] & R & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
set(loop:=fun n d=>While(chunk_guard(strlit "i")(strlit "n")d true)(word_copy_block n 0 d)).
change(evaluate(Seq(If Ycss(Seq(loop 4%nat 32)(loop 1%nat 8))panLang.Skip)YdF3,entry)=(Some(panSem.Return ret),last))in R.
assert(DE:Ya entry(strlit "dst")dst)by(apply Yav;[discriminate|exact DB]).
assert(SE:Ya entry(strlit "src")src)by(apply Yav;[discriminate|exact SB]).
assert(C:cursor entry(strlit "i")(strlit "n")0 size)by(split;[apply YaS|apply Yav;[discriminate|exact Len]]).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R;
rewrite(Ygod _ _ _ DE SE)in R.
assert(Z:bool_decide(YbC8 dst src)=true)by(apply bool_decide_spec;exact Align);rewrite Z in R.
cbn[ValWord]in R;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in R;cbn iota in R.
destruct(evaluate(Seq(loop 4%nat 32)(loop 1%nat 8),entry))as[[res|]u]eqn:W.
- injection R as -> _;destruct(Ydl _ _ _ _ _(YaUc _(word_copy_block 4 0 32)eq_refl)W)as(m & _ & Bad);exfalso;exact(YaUc _(word_copy_block 1 0 8)eq_refl _ _ _ Bad).
- destruct(Ya3 _ _ _ _ W)as(v & Big & Small).
destruct(Yhrp s entry v dst src size 0 4 32 eq_refl ltac:(lia)AD AS Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl(N.le_0_l _)C DE SE(YfHk _ _ _)Big)
as(i & I & Bound & _ & Ci & Di & Si & Pi).
destruct(Yhrp s v u dst src size i 1 8 eq_refl ltac:(lia)AD AS ltac:(lia)D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl I Bound Ci Di Si Pi Small)
as(j & _ & J & _ & Cj & Dj & Sj & Pj).
exact(YgWv s u last dst src size j ret ltac:(lia)D S Sep J Cj Dj Sj Pj R).
Qed.
End Qdio.

Module QkU.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import QfZ Qdio Q2w Qjd Qk3.
Lemma YejA {F} (s t:state 64 F)de se len dst src size:
code s=Yi ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/ w2n src+size<=w2n dst) ->
evaluate(copy_call de se len,s)=(None,t) ->Q2w.copy_prefix s t dst src size.
Proof.
intros C D S Len Fit DR SR Sep E;unfold copy_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite D,S,Len in E;cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,(proj2 scan_code_lookup)in E;destruct(_ && _)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_memcpy,entry))as[[r|]u]eqn:R;try discriminate E;destruct r;try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as <-.
exact(YjEt entry u dst src size _ Fit DR SR Sep eq_refl eq_refl eq_refl R).
Qed.
Definition slot_address keys(idx:word 64)stride:=byte_offset keys(w2n idx*stride).
Theorem Yjrf {F} (s t:state 64 F)tab keys idx stride size key:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
memaddrs s(tab+n2w 32)%w ->Yj s tab 32=Word keys ->
Ya s(strlit "n")idx ->Ya s(strlit "stride")(n2w stride) ->Ya s(strlit "klen")(n2w size) ->
size+32<dimword 64 ->w2n(slot_address keys idx stride)+size<=dimword 64 ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
evaluate(Y5R,s)=(None,t) ->Q2w.copy_prefix s t(slot_address keys idx stride)key size.
Proof.
intros C T K Dom H I Str L Fit DR SR Sep Run;eapply(YejA s t YXU(Var Local(strlit "key"))(Var Local(strlit "klen")) (slot_address keys idx stride)key size C);[|exact K|exact L|exact Fit|exact DR|exact SR|exact Sep|exact Run].
unfold YXU;cbn[eval extra.OPT_MMAP];rewrite(Ydn _ _ _ _ T Dom H),I,Str.
change(Some(ValWord(keys+(idx*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys idx stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n idx)at 1;rewrite word_mul_n2w;reflexivity.
Qed.
End QkU.

Module QHy.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.




Import Q0N Q3Z Q8k QkU Qk3.
Definition YyW {F} (s:state 64 F)tab nodes order root size current cap live tag stored:=
YFk s tab nodes order root(n2w size)current cap live tag /\
YMv s nodes live tag stored(n2w(size*8)) /\YRa s nodes live tag stored(n2w(size*8)).
End QHy.

Module Qbfy.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QaJy QKv QaI Qad QT QY Qak QU Qgn Qea Qbd Qat QaF QaC QaX QmG.
Open Scope N_scope.
Local Opaque evaluate.

Definition Yajy : exp 64 :=
Op Add[YeB 40;Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].

Lemma Yhl0 {F} (s t:state 64 F)tab nodes order cap idx value ret :
YlR tab nodes order cap -> w2n idx<=cap ->
eval s(YeB 40)=Some(ValWord nodes) -> Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\ forall off,off<88 -> Yj t tab off=Yj s tab off.
Proof.
intros(Low & Room & End)Id Nodes Leaf V Run.
change(evaluate(Seq(Store Yajy(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;
destruct(_<=?_)in Done;[injection Done as _ <-|discriminate Done].
assert(A:eval s Yajy=Some(ValWord(YbJ nodes idx(n2w 8)))).
{ unfold Yajy.
cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
assert(B:w2n tab+88<=w2n(YbJ nodes idx(n2w 8))).
{ rewrite(YqO _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact Id|reflexivity]. } exact(proj2(YexO _ _ _ _ _ _ _ A V B Write)).
Qed.
End Qbfy.

Module Q8E.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QaJy QKv QaI Qad QT QY Qak QU Qgn Qea Qbd Qat QaF QaC QaX QmG.
Open Scope N_scope.
Local Opaque evaluate.

Import Qbfy Qid QgP.
Lemma Ya09 {F} (s t:state 64 F)nodes idx value ret :
eval s(YeB 40)=Some(ValWord nodes) -> Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\forall p,p<>YbJ nodes idx(n2w 8) ->memory t p=memory s p.
Proof.
intros Nodes Leaf V Run.
change(evaluate(Seq(Store Yajy(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;
destruct(_<=?_)in Done;[injection Done as _ <-|discriminate Done].
assert(A:eval s Yajy=Some(ValWord(YbJ nodes idx(n2w 8)))).
{ unfold Yajy.
cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
split;[exact(proj1(evaluate_invariants _ _ _ _ Write))|exact(YaeB _ _ _ _ _ _ A V Write)].
Qed.

Theorem YlGB {F} (s t:state 64 F)tab nodes order cap idx value ret bits(live:word 64->Prop)tag :
YlR tab nodes order cap -> w2n idx<=cap -> (forall i,live i ->w2n i<=cap) ->
tag idx=bits ->Yqv s nodes bits live tag ->
eval s(YeB 40)=Some(ValWord nodes) -> Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->Yqv t nodes bits live tag.
Proof.
intros(Low & Room & End)Ix Bound Leaf Order Nodes Binding Value Run.
destruct(Ya09 _ _ _ _ _ _ Nodes Binding Value Run)as(Dom & Mem).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(Keep:forall i off w,live i ->off<32 ->(i<>idx \/ off<>8) ->
Ykm s nodes i off w -> Ykm t nodes i off w).
{ intros i off w Alive Small Dist[V D];unfold Ykm,Yfa in *;rewrite Dom;split;[|exact D].
rewrite Mem;[exact V|]. intro Eq;apply(f_equal w2n)in Eq.
assert(O:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite(YqO nodes i(n2w off)cap Fit(Bound i Alive)ltac:(rewrite O;exact Small)),
(YqO nodes idx(n2w 8)cap Fit Ix ltac:(reflexivity)),O in Eq.
change(w2n(n2w 8:word 64))with 8 in Eq.
assert(Ei:w2n i=w2n idx)by lia. apply(f_equal(@n2w 64))in Ei;rewrite !n2w_w2n in Ei;subst idx;destruct Dist as[Ne|Ne];[contradiction|apply Ne;lia]. }
intros i Alive;destruct(Order i Alive)as(V & Width & Edges).
split.
- apply(Keep i 24(tag i)Alive);[reflexivity|right;discriminate|exact V].
- split;[exact Width|].
intros Internal;destruct(Edges Internal)as(l & h & VL & VH & Links).
exists l,h;split;[apply(Keep i 8 l Alive ltac:(reflexivity));[left;intro E;subst i;exact(Internal Leaf)|exact VL]|].
split;[apply(Keep i 16 h Alive ltac:(reflexivity));[right;discriminate|exact VH]|exact Links].
Qed.
End Q8E.

Module Qmi.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP.
Import Q27 Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.




Import Q0N Q3Z Q8k QkU Qk3.
Import QIC QiL.
Section Transport.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(nodes relocated bits:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Hypothesis tree:Yqv s nodes bits live tag.
Definition link_frame:=forall i(side:bool),live i ->tag i<>bits ->
YjY t relocated i(if side then 16 else 8)=YjY s nodes i(if side then 16 else 8).
Lemma YgcA i(side:bool):live i ->tag i<>bits ->live(YjY s nodes i(if side then 16 else 8)).
Proof.
intros L N;destruct(tree i L)as(_ & _ & Edges);destruct(Edges N)as(l & h & Lf & Hf & LL & LH & _).
destruct side;[rewrite(link_value _ _ _ _ _(proj1 Hf))|rewrite(link_value _ _ _ _ _(proj1 Lf))];assumption.
Qed.
Lemma Yay6 i j:link_frame ->below t relocated tag bits i j ->live i ->
live j /\below s nodes tag bits i j.
Proof.
intros Same Path;induction Path as[v|v side c leaf Internal Edge Rest IH];intro Live.
- split;[exact Live|apply below_self].
- rewrite(Same v side Live Internal)in Edge;subst c.
destruct(IH(YgcA v side Live Internal))as(End & Old).
split;[exact End|eapply below_child;[exact Internal|reflexivity|exact Old]].
Qed.
Theorem YccZ stored new_stored:link_frame ->
(forall leaf q,live leaf ->tag leaf=bits ->w2n q<w2n bits ->Yc6 t(new_stored leaf)q=Yc6 s(stored leaf)q) ->
YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->
YMv t relocated live tag new_stored bits /\YRa t relocated live tag new_stored bits.
Proof.
intros Same Keys Part Prefix;split.
- intros i side leaf Live Internal Leaf Path.
rewrite(Same i side Live Internal)in Path.
destruct(Yay6 _ _ Same Path(YgcA i side Live Internal))as(Valid & Old).
destruct(tree i Live)as(_ & Bound & _).
assert(Strict:w2n(tag i)<w2n bits)by(destruct(N.eq_dec(w2n(tag i))(w2n bits));[exfalso;apply Internal;apply word_eq_w2n;assumption|lia]).
rewrite(Keys leaf(tag i)Valid Leaf Strict);exact(Part i side leaf Live Internal Leaf Old).
- intros i x y Live X Y PX PY q Q.
destruct(Yay6 _ _ Same PX Live)as(LX & AX);destruct(Yay6 _ _ Same PY Live)as(LY & AY).
pose proof(proj1(proj2(tree i Live)))as Bound;rewrite(Keys x q LX X ltac:(lia)),(Keys y q LY Y ltac:(lia)).
exact(Prefix i x y Live X Y AX AY q Q).
Qed.
End Transport.
End Qmi.

Module QcTf.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Import Qak1 QwH.
Import alignment.
Import Qki QkU Q2w Qjd.
Theorem YjrM {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlR tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yaj s tab 40 nodes ->Yaj s tab 24 pos ->Yaj s tab 48 order ->
evaluate(Ya5O,s)=(Some(panSem.Return ret),t) ->
forall a,w2n tab+88<=w2n a ->w2n a<w2n nodes ->Yg7 t a=Yg7 s a.
Proof.
intros Layout BI BP T I K V Ns Count Ord Run a Low High.
pose proof(YcqY _ _ _ _ _ _ _ _ _ _ _ Layout BI BP T I K V Ns Count Ord Run)as Keep.
destruct Layout as(_ & Room & Limit);pose proof(w2n_lt order)as OF.
assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
assert(Stay:memory t(byte_align a)=memory s(byte_align a)).
{ apply Keep.
- intros(off & In & Eq);cbn[List.In]in In;assert(B:w2n(n2w off:word 64)<32)
by(repeat destruct In as[<-|In];try contradiction;reflexivity).
apply(f_equal w2n)in Eq;rewrite(YqO nodes idx _ cap ltac:(lia)BI B)in Eq;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs _ _ _ Limit BP)in Eq;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(Yq tab 24 ltac:(pose proof(w2n_lt a);lia))in Eq;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Endian & _).
unfold Yg7,mem_load_byte;rewrite Stay,Domain,Endian;reflexivity.
Qed.
End QcTf.

Module QcTg.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Import Qak1 QwH.
Import Q2w QkU QcTf Qjd.
Theorem YfGs {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value key ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
(forall j,j<size ->Yg7 t(byte_offset(slot_address keys idx stride)j)=Yg7 s(byte_offset key j)) /\
(forall a,w2n keys<=w2n a ->w2n a<w2n nodes ->(forall j,j<size ->a<>byte_offset(slot_address keys idx stride)j) ->Yg7 t a=Yg7 s a).
Proof.
intros Code T I K SR Sep V(Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbJe two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & Upper & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Addr:w2n(slot_address keys idx stride)=w2n keys+w2n idx*stride)
by(unfold slot_address;apply Yzo;pose proof(w2n_lt nodes);lia).
assert(Key2:Ya two(strlit "key")key)by(repeat(apply Yav;[discriminate|]);exact K).
destruct(Yjrf two u tab keys idx stride size key Code T2 Key2(proj1 Key)(proj2 Key)I2
(YaS _ _ _)K2 Small ltac:(rewrite Addr;pose proof(w2n_lt nodes);lia)SR Sep Copy)as(Copied & Rest).
pose proof(YjrM u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes)(Slots 24 _ ltac:(lia)Count)(Slots 48 _ ltac:(lia)Ord)Stores)as Preserve.
split.
- intros j J;set(a:=byte_offset(slot_address keys idx stride)j).
assert(Where:w2n a=w2n keys+w2n idx*stride+j)by(unfold a;rewrite Yzo,Addr;pose proof(w2n_lt nodes);lia).
change(Yg7 fin a=Yg7 two(byte_offset key j));rewrite Preserve by lia;exact(Copied j J).
- intros a Lo Hi Outside;change(Yg7 fin a=Yg7 two a);rewrite Preserve by lia;exact(Rest a Outside).
Qed.
End QcTg.

Module Qai8.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Import Qak1 QwH.
Import Q2w QkU QcTf Qjd.
Import QcTg Qk3.
Lemma YcBN keys idx stride j:
w2n keys+w2n idx*stride+j<dimword 64 ->
w2n(byte_offset(slot_address keys idx stride)j)=w2n keys+w2n idx*stride+j.
Proof.
intros Fit;unfold slot_address;assert(B:w2n(byte_offset keys(w2n idx*stride))=w2n keys+w2n idx*stride)by(apply Yzo;lia).
rewrite Yzo,B;lia.
Qed.
Theorem YfGq {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value key ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "key")key ->
w2n key+size<=dimword 64 ->(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yzb s tab idx size stride keys nodes order pos cap ->
size<=stride ->evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->
Yc6 t(slot_address keys idx stride)bit=Yc6 s key bit /\
forall old,old<>idx ->w2n keys+w2n old*stride+size<=w2n nodes ->
Yc6 t(slot_address keys old stride)bit=Yc6 s(slot_address keys old stride)bit.
Proof.
intros Code T I K SR Sep V Layout Width Run bit Small.
destruct(YfGs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Code T I K SR Sep V Layout Run)as(Copy & Other).
destruct Layout as(_ & _ & _ & Header & Room & _);pose proof(w2n_lt nodes)as End.
set(j:=w2n bit/8);assert(J:j<size)by(unfold j;apply N.div_lt_upper_bound;lia).
unfold Yc6;fold j;change(slot_address keys idx stride+n2w j)%w with(byte_offset(slot_address keys idx stride)j);rewrite(Copy j J);split;[reflexivity|].
intros old Diff OldRoom;set(a:=byte_offset(slot_address keys old stride)j).
change(Yg7 t(slot_address keys old stride+n2w j)%w)with(Yg7 t a);change(Yg7 s(slot_address keys old stride+n2w j)%w)with(Yg7 s a).
assert(A:w2n a=w2n keys+w2n old*stride+j)by(unfold a;apply YcBN;lia).
rewrite Other;try lia;[reflexivity|].
intros k Bound Eq;apply(f_equal w2n)in Eq;rewrite A,YcBN in Eq by lia.
assert(Ne:w2n old<>w2n idx)by(intro E;apply Diff;apply word_eq_w2n;exact E).
destruct(N.lt_ge_cases(w2n old)(w2n idx));nia.
Qed.
End Qai8.

Module QbFs.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import QbRG Qki QiL Q9h.
Import QKv Qja Q8E Qbfy QaJy QmG.
Lemma Yhl1 {F} (s t:state 64 F)tab nodes order root bytes count cap live tag idx value ret :
YFk s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->
YFk t tab nodes order root bytes count cap live tag.
Proof.
intros(R & Cap & Len & Count & Ns & Ord & Root & (Tree & Live & B & Parents) & Order)Li Tag T I V Run.
pose proof(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
pose proof(YlGB s t tab nodes order cap idx value ret _ live tag R(B _ Li)B Tag Tree Read I V Run)as NewTree.
destruct(Ya09 _ _ _ _ _ _ Read I V Run)as(Dom & Mem).
destruct(Yhl0 s t tab nodes order cap idx value ret R(B _ Li)Read I V Run)as(_ & Header).
assert(Slot:forall off w,off<88 ->Yaj s tab off w ->Yaj t tab off w)
by(intros off w Small[D Old];split;[rewrite Dom;exact D|rewrite Header by exact Small;exact Old]).
pose proof R as(Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(A:w2n(YbJ nodes idx(n2w 8))=w2n nodes+w2n idx*32+8)
by(exact(YqO nodes idx(n2w 8)cap Fit(B _ Li)ltac:(reflexivity))).
assert(Field:forall i off,live i ->off<32 ->off<>8 ->YjY t nodes i off=YjY s nodes i off).
{ intros i off Valid Small Different;unfold YjY;rewrite Mem;[reflexivity|].
intro Eq;apply(f_equal w2n)in Eq.
assert(O:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite A,(YqO nodes i(n2w off)cap Fit(B _ Valid)ltac:(rewrite O;exact Small)),O in Eq;lia. }
split;[exact R|split;[exact Cap|]];do 5(split;[apply Slot;[reflexivity|assumption]|]).
split.
- split;[exact NewTree|split;[exact Live|split;[exact B|]]].
intros i Valid Leaf;destruct(Parents i Valid Leaf)as(Position & Parent).
rewrite(Field i 16 Valid ltac:(reflexivity)ltac:(discriminate)),(Field i 0 Valid ltac:(reflexivity)ltac:(discriminate)).
split;[exact Position|];intro Diff;destruct(Parent Diff)as(VParent & Internal & G).
cbv zeta;rewrite(Field _ 0 VParent ltac:(reflexivity)ltac:(discriminate));auto.
- intros j Below;destruct(Order j Below)as(i & Entry & Valid);exists i;split;[|exact Valid].
rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n)in Eq.
rewrite(YMs order j cap OR ltac:(lia)),A in Eq;pose proof(B _ Li);lia.
Qed.
End QbFs.

Module Qaec.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import QbRG Qki QiL Q9h.
Import QKv Qja Q8E Qbfy QaJy QmG.
Import alignment.
Import Qmi QHy Q8k Q3Z Qk3 QagC QkU Q2w Qai8 QbFs QHa.
Theorem YcEM {F} (s t:state 64 F)tab keys nodes order root size stride count cap live tag idx value ret:
let stored:=fun i=>slot_address keys i stride in
YyW s tab nodes order root size count cap live tag stored ->
w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->
live idx ->tag idx=n2w(size*8) ->
Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order root size count cap live tag stored.
Proof.
intros stored(Index & Part & Prefix)Low Room Size Live Leaf T I V Run.
assert(Cast:(n2w size*n2w 8)%w=(n2w(size*8):word 64))by apply word_mul_n2w.
split;[apply(Yhl1 s t tab nodes order root(n2w size)count cap live tag idx value ret Index Live);[rewrite Cast;exact Leaf|exact T|exact I|exact V|exact Run]|].
destruct Index as(Ranges & Cap & Len & Count & Ns & Ord & Root & (Tree & Valid & Bounds & Parents) & Order).
rewrite Cast in Tree;pose proof(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(Ya09 _ _ _ _ _ _ Read I V Run)as(_ & Mem).
apply(YccZ s t nodes nodes(n2w(size*8))live tag Tree stored stored);[| |exact Part|exact Prefix].
- intros i side Li Ne;unfold YjY;rewrite Mem;[reflexivity|intro Eq].
destruct(YagN nodes order cap i idx(if side then 16 else 8)8(proj1(proj2 Ranges))
(Bounds _ Li)(Bounds _ Live)ltac:(destruct side;reflexivity)eq_refl Eq)as(ID & _);subst i;contradiction.
- intros leaf q Lf End Q;set(j:=w2n q/8);assert(J:j<size).
{ unfold j;apply N.Div0.div_lt_upper_bound;assert(B:w2n(n2w(size*8):word 64)<=size*8)by(rewrite w2n_n2w;apply N.Div0.mod_le);lia. }
unfold Yc6;fold j;f_equal;apply(YaN1 _ _ _ _ _ Run);apply Mem.
refine(proj2(Ybty tab nodes order cap(byte_offset(stored leaf)j)Ranges _ _)idx 8(Bounds _ Live)ltac:(lia)).
all:assert(Prod:w2n leaf*stride<=cap*stride)by(apply N.mul_le_mono_r;exact(Bounds _ Lf));
unfold stored;rewrite YcBN by(pose proof(w2n_lt nodes);nia);nia.
Qed.
End Qaec.

Module QbV4.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX.
Import QMh QX4 QgP.

Import QbvL.
Import QaJy QayG QGK QvE QaoU QmM QZn Qac QaP.
Import QbmK QaZF QbkQ QbbH.
Lemma YhdU {F} (s t:state 64 F)tail a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->size*8<dimword 64 ->Y5o s a b size ->
evaluate(YcQC tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8 /\
evaluate(tail,set_clock fuel(set_var(strlit "d")(ValWord d)s))=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin.
Proof.
intros M B A Len Fit D Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b))in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite B,A,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1 database_declarations)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct D as(j & x & y & Small & X & Y & Diff).
destruct(YiME entry z b a j size y x val(proj1 M)eq_refl eq_refl eq_refl Small Fit Y X ltac:(congruence)Call)as(d & -> & Width).
pose proof(@YBX F _(fun w=>w) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_htab_first_diff)eq_refl entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s))by(apply YaYU;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite <-Eq;auto.
Qed.
End QbV4.

Module QabS.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX.
Import QMh QX4 QgP.

Import QbvL.
Import QaJy QayG QGK QvE QaoU QmM QZn Qac QaP.
Import Q8E Qbfy QKv.
Import Qja QbFs.
Import QbV4 QbmK QbbH QaZF.
Theorem YcLR {F} (s t:state 64 F)a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin,w<>n2w 0 /\ evaluate(YPV,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin) \/
(exists f g d fin,w2n d<size*8 /\evaluate(YG9 Yka,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros M B A Len Width E;rewrite Yc87 in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b))in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(YZc entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s))by(apply YaYU;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s))in *.
unfold YbB2 in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body YcAc eval]in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val)by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as[[w]| | ];try discriminate Tail.
cbn[ValWord word_cmp]in Tail;destruct(bool_decide(w=n2w 0))eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(YaaP,pre)=(Some(panSem.Return ret),u))in Tail.
assert(Key:eval pre YpW=Some(ValWord a))by(unfold pre,YpW in *;cbn[eval extra.OPT_MMAP set_clock set_var set_locals locals]in *;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:Ya pre(strlit "key")b)by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply Yav;[discriminate|exact B]).
assert(Lp:Ya pre(strlit "klen")(n2w size))by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply Yav;[discriminate|exact Len]).
pose proof(Ycyx entry z a b size M eq_refl eq_refl eq_refl Width Call)as D.
destruct(YhdU pre u(YG9 Yka)a b size ret M Bp Key Lp
ltac:(destruct Width as[->| ->];reflexivity) (YaNz pre entry _ _ _ eq_refl D)Tail)as(d & g & fin & Small & Run & Fr).
right;exists(clock cont),g,d,fin;auto.
- cbn[negb]in Tail;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
destruct(evaluate(YPV,pre))as[[rr|]fin]eqn:Up;[injection Tail as -> <-|contradiction(YddS _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|auto].
Qed.
End QabS.

Module Qb1H.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.

Import QOt QKv QgP.
Import Qja QiL.
Import Qr4.
Theorem Yg7w {F} (s:state 64 F)tab keys nodes order size stride cap:
1<=cap ->YcxW s tab keys nodes order(n2w 0) (n2w 1)size stride cap ->
YFk s tab nodes order(n2w 1) (n2w size) (n2w 1)cap(fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Ix((R & _ & _ & _ & _ & Len & _ & _ & Ns & Count & Ord) & _ & Root & Tree & Entry & Back).
split;[exact R|split;[exact Ix|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
- split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;exact Ix|]]].
intros i -> _;split;[unfold YjY,Yfa in *;rewrite Back;apply N.le_0_l|contradiction].
- intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia.
replace j with(n2w 0:word 64)by(rewrite <-(n2w_w2n j),E;reflexivity).
exists(n2w 1);auto.
Qed.
End Qb1H.

Module Qb1I.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QMh.
Import QcfL.
Import Q66 QcpG QiL Qk3.
Import QcBR.
Import Q3Z QIC.
Lemma Yghs {F} (s:state 64 F)nodes tag bits i j:
tag i=bits ->below s nodes tag bits i j ->i=j.
Proof. intros End Path;inversion Path;subst;congruence. Qed.
Theorem Ye8h {F} (s:state 64 F)nodes bits root stored:
YMv s nodes(fun i=>i=root)(fun _=>bits)stored bits.
Proof. intros i side leaf _ Internal;contradiction. Qed.
End Qb1I.

Module Qb8b.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QMh.
Import QcfL.
Import Q66 QcpG QiL Qk3.
Import QcBR.
Import Q3Z QIC.
Import Qb1I Q8k.
Theorem Ye8i {F} (s:state 64 F)nodes bits root stored:
YRa s nodes(fun i=>i=root)(fun _=>bits)stored bits.
Proof.
intros i x y _ _ _ X Y q _;pose proof(Yghs _ _ _ _ _ _ eq_refl X);
pose proof(Yghs _ _ _ _ _ _ eq_refl Y);congruence.
Qed.
End Qb8b.

Module Qad1.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.
Import QabS QbFs Qb1H QKv QGK.
Import QHy Q0N Qb1I Qb8b Q3Z Q8k QkU Qk3.


Lemma YaKv {F} (s t:state 64 F)tab nodes order root size count cap live tag stored:
Yl t=Yl s ->YyW s tab nodes order root size count cap live tag stored ->
YyW t tab nodes order root size count cap live tag stored.
Proof.
intros Frame H;change(YyW(Yl t)tab nodes order root size count cap live tag stored);rewrite Frame;exact H.
Qed.
End Qad1.

Module QabT.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QbRF.
Import Qk3 QcTc QOt QiL.
Import Q66.
Import Qgn QX4 QcD Qav QaX QaI.
Theorem YanT {F} (s t:state 64 F)tab bytes nodes root live tag key ret :
Ya s(strlit "key")key ->
Ya s(strlit "t")tab -> Yaj s tab 0 bytes -> Yaj s tab 40 nodes ->
Yaj s tab 56 root -> Yqv s nodes(bytes*n2w 8)%w live tag -> live root ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=(bytes*n2w 8)%w)root i.
Proof.
intros Key T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits & last & Read & Body & ->).
change(eval s YaDs=Some bits)in Read;unfold YaDs in Read;cbn[eval extra.OPT_MMAP]in Read;
rewrite(Ydn s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr & mid & Read & Tail & ->).
change(eval one(YeB 40)=Some ptr)in Read;rewrite(Ydn one tab 40 nodes ltac:(apply Yav;[discriminate|exact T])D40 H40)in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i & fin & Read & Run & ->).
change(eval two(YeB 56)=Some i)in Read;rewrite(Ydn two tab 56 root ltac:(repeat(apply Yav;[discriminate|]);exact T)D56 H56)in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root)two)in *.
destruct(Ydl Yzz(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y6X(strlit "t")Yzz eq_refl a b _ R)))Run)as(u & Loop & End).
destruct(YkVJ entry u nodes(bytes*n2w 8)%w live tag key root(YwD s nodes key tag)O
ltac:(apply Yav;[discriminate|apply YaS])ltac:(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]])
(YaS _ _ _)Live ltac:(repeat(apply Yav;[discriminate|]);exact Key)eq_refl Loop)as(leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End QabT.

Module Qaas.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP.
Import Q27 Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.




Import Q0N Q3Z Q8k QkU Qk3.
Import QIC QiL.
Import Qmi.
Definition YEY {F} (s:state 64 F)nodes bits live tag stored n witness d(side:bool):=
below s nodes tag bits n witness /\tag witness=bits /\
YMv s nodes live tag stored bits /\YRa s nodes live tag stored bits /\
forall x,tag x=bits ->below s nodes tag bits n x ->Yc6 s(stored x)d=Some(negb side).
Definition Y2k {F} (s:state 64 F)nodes bits live tag stored n witness d nl key side:=
YEY s nodes bits live tag stored n witness d side /\Yc6 s key d=Some side /\
Yc6 s(stored nl)d=Some side /\forall q,w2n q<w2n d ->Yc6 s(stored nl)q=Yc6 s(stored witness)q.
Theorem Ya6t {F G} (s:state 64 F)(t:state 64 G)nodes relocated bits live tag stored copied n witness d side:
Yqv s nodes bits live tag ->Yqv t relocated bits live tag ->live n ->w2n d<w2n bits ->
link_frame s t nodes relocated bits live tag ->
(forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Yc6 t(copied i)q=Yc6 s(stored i)q) ->
YEY s nodes bits live tag stored n witness d side ->
YEY t relocated bits live tag copied n witness d side.
Proof.
intros Old New Sub Small Links Keys(Path & Leaf & Part & Prefix & Opp).
assert(Back:link_frame t s relocated nodes bits live tag)by(intros i b V I;symmetry;exact(Links i b V I)).
destruct(Yay6 t s relocated nodes bits live tag New n witness Back Path Sub)as(_ & Located).
destruct(YccZ s t nodes relocated bits live tag Old stored copied Links Keys Part Prefix)as(P & C).
split;[exact Located|split;[exact Leaf|split;[exact P|split;[exact C|]]]].
intros x X Desc;destruct(Yay6 s t nodes relocated bits live tag Old n x Links Desc Sub)as(Valid & Before).
rewrite(Keys x d Valid X Small);exact(Opp x X Before).
Qed.
End Qaas.

Module Qbyx.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea Qd0.
Import Qid.
Import QgP QaI QMs.
Lemma YiRx {F} (s t:state 64 F)tab nodes free successor ret :
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "f")free ->
Yaj s tab 40 nodes -> Ykm s nodes free 0 successor ->
evaluate(YavR,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ Yj t tab 72=panSem.Word successor.
Proof.
intros C T Fv[D N] [Link Valid]E;split;[exact(globals_check_sound _ YzT YavR eq_refl s t _ C E)|].
destruct(returned_decl _ _ _ _ _ _ _ E)as(ns & u & ReadNodes & Run & ->).
change(eval s(YeB 40)=Some ns)in ReadNodes;rewrite(Ydn _ _ _ _ T D N)in ReadNodes;injection ReadNodes as <-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & Writes & ->).
change(eval one(panLang.Load One(YGC(strlit "f") (n2w 0)))=Some v)in Read.
rewrite(Yar9 one nodes free 0(strlit "f")successor(YaS _ _ _)ltac:(apply Yav;[discriminate|exact Fv])Link Valid)in Read;injection Read as <-.
set(two:=set_var(strlit "nf") (ValWord successor)one)in *.
assert(T2:Ya two(strlit "t")tab)by(repeat(apply Yav;[discriminate|]);exact T).
destruct(YcM _ _ _ _ _ _ Writes)as(z & Put & End).
destruct(YbE two z _(Var Local(strlit "nf"))_ successor(Ybc two _ tab(n2w 72)T2) (YaS _ _ _)Put)as(_ & Slot & _).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _ <-;exact Slot|discriminate End].
Qed.
Lemma Ycfv {F} (s t:state 64 F)tab nodes free successor ret :
code s=Yi -> Yaj s tab 40 nodes -> Ykm s nodes free 0 successor ->
Ya s(strlit "t")tab -> memaddrs s(tab+n2w 72)%w -> Yj s tab 72=panSem.Word free ->
free<>n2w 0 -> evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ Yj t tab 72=panSem.Word successor.
Proof.
intros C Ns Link T Dom Cell Nonzero Run;rewrite YagK in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Dom Cell)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord free)s)in *.
assert(Fv:Ya one(strlit "f")free)by apply YaS.
assert(G:eval one YG8=Some(ValWord(n2w 1))).
{ cbn[YG8 eval];rewrite Fv;cbn[ValWord word_cmp].
destruct(bool_decide(free=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
destruct(evaluate(YavR,one))as[[r|]endst]eqn:E;[injection Body as -> <-|exact(False_ind _(Ycnw _ _ E))].
exact(YiRx one endst tab nodes free successor ret C ltac:(apply Yav;[discriminate|exact T])Fv Ns Link E).
Qed.
End Qbyx.

Module QabF.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qaar QwX.
Import QgP Qbyx QMs Q4q.
Theorem YbsV {F} (s t:state 64 F)tab nodes idx bit ret:
Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->Yaj s tab 40 nodes ->
evaluate(Y71,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (forall k,List.In k[0;8;16;24] ->memaddrs s(YbJ nodes idx(n2w k))) /\
forall a,memory t a=initialized_word Yade nodes idx bit a(memory s a).
Proof.
intros T I Bit[D Ns]Tail;destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & Get & Init & ->).
change(eval s(YeB 40)=Some v)in Get;rewrite(Ydn _ _ _ _ T D Ns)in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Dom:forall k,List.In k[0;8;16;24] ->memaddrs s(YbJ nodes idx(n2w k))).
{ intros k In;exact(YeAp Yade stores last nodes idx bit ret ltac:(apply YaS)
ltac:(apply Yav;[discriminate|exact I])ltac:(apply Yav;[discriminate|exact Bit])Init k In). }
destruct(YeAo Yade stores last nodes idx bit ret ltac:(apply YaS)
ltac:(apply Yav;[discriminate|exact I])ltac:(apply Yav;[discriminate|exact Bit])Init)as(-> & Mem);auto.
Qed.
End QabF.

Module QcfO.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qaar QwX.
Import Qbji QHa Qki Qvx.
Import QabF QwH.
Theorem YdAA {F} (s t:state 64 F)tab nodes order next cap bit ret:
YlR tab nodes order cap ->w2n next<=cap ->
Ya s(strlit "n")next ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yaj s tab 40 nodes ->
evaluate(Y71,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\Yfa t nodes next 24 bit /\
(forall off,off<64 ->Yj t tab off=Yj s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(Ye8 order j)=memory s(Ye8 order j)).
Proof.
intros Layout Next I T Bit Ns Run;pose proof Layout as(Lo & NR & OR).
destruct(YbsV s t tab nodes next bit ret T I Bit Ns Run)as(Id & Dom & Mem).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~YTo nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,YUG by exact Out;reflexivity. }
split;[exact Id|split;[unfold Yfa;rewrite Mem,Yehk by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(Ydg tab off 64 ltac:(change(off<18446744073709551616);lia)ltac:(reflexivity)))in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32)by(cbn[List.In]in In;lia).
exact(Yyl tab nodes cap next(n2w k)off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia])ltac:(lia)Eq).
- split.
+ intros i off Ix Diff O;apply Keep.
* intro Eq;apply(Yyl tab nodes cap i(n2w off)64 Sep Ix ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia])ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(YagN nodes order cap i next off k NR Ix Next O ltac:(cbn[List.In]in In;lia)Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs _ _ _ OR J)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64))with 64 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(YaNa tab nodes order cap next next j k Layout Next Next J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
Qed.
End QcfO.

Module Qah5.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import QLC Q4T QabF QcfO.
Definition YaBR {F} (s:state 64 F)tab keys nodes ord root size stride pos ni nl n p d cap live tag :=
Yzb s tab ni size stride keys nodes ord(pos+n2w 1)%w cap /\
YMK s tab nodes ord root(n2w size)pos nl cap live tag /\
insertion_parent live tag(YlN s nodes)root d p n /\ Ykm s nodes ni 24 d /\
memaddrs s(YbJ nodes ni(n2w 8)) /\memaddrs s(YbJ nodes ni(n2w 16)).
Theorem YeAY {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag ret:
Yzb s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->
YMK s tab nodes order root(n2w size)pos nl cap live tag ->
insertion_parent live tag(YlN s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->
Ya s(strlit "n")ni ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->
evaluate(Y71,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\YaBR t tab keys nodes order root size stride pos ni nl n p d cap live tag.
Proof.
intros Layout(Root & Tree & TL & Back & Entries)Par Fresh Dist BL Id T Bit Run.
pose proof Layout as(Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(YbsV s t tab nodes ni d ret T Id Bit Ns Run)as(_ & D & _).
destruct(YdAA s t tab nodes order ni cap d ret Ranges BI Id T Bit Ns Run)as(V & Internal & Header & Other & Order).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[exact V|split;[exact(YbtQ s t _ _ _ _ _ _ _ _ _ Dom Header Layout)|]].
pose proof Tree as(_ & _ & B & _).
assert(Field:forall i off,live i ->off<32 ->memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off L Small;apply Other;[exact(B i L)|intro Eq;apply Fresh;rewrite <-Eq;exact L|exact Small]. }
split.
- split;[destruct Root as(RD & Cell);split;[rewrite Dom;exact RD|rewrite Header by lia;exact Cell]|split].
+ apply(Y0j s t nodes nodes root _ cap live tag Tree);intros i off L Small;split;[exact(Field i off L Small)|rewrite Dom;auto].
+ split;[destruct TL as(Val & M);split;[unfold Yfa;rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact M]|].
split;[unfold Yfa;rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;destruct(Entries j J)as(i & E & Valid);exists i;split;[rewrite(Order j ltac:(lia));exact E|exact Valid].
- split.
+ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge.
+ split;[split;[exact Internal|rewrite Dom;apply D;cbn;auto]|split;rewrite Dom;apply D;cbn;auto].
Qed.
End Qah5.

Module QamO.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QajA QwH.
Import alignment.
Import Qai8 Q2i Q2w QkU Qjd Qk3.
Theorem YfgN {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret :
Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->Yc6 t(slot_address keys next stride)bit=Yc6 s key bit /\
forall old,old<>next ->w2n old<=cap ->Yc6 t(slot_address keys old stride)bit=Yc6 s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:Ya pre(strlit "key")key)by(apply Yav;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 64)%w ->Yg7 pre a=Yg7 s a).
{ intros a Safe;change(Yg7 z a=Yg7 entry a);unfold Yg7,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node)as(Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(YfGq pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp
(YaS _ _ _)Kp SR Sep Vp(YZS _ _ _ _ _ _ _ _ _ _ LayoutP Ix)Width Tail bit B)as(New & Prior).
set(j:=w2n bit/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(Yc6 fin(slot_address keys next stride)bit=Yc6 s key bit);rewrite New;unfold Yc6;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes)by nia.
change(Yc6 fin(slot_address keys old stride)bit=Yc6 s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold Yc6;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j)by(unfold a;apply YcBN;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 64)%w)in Eq;rewrite(Yq tab 64 ltac:(pose proof(w2n_lt keys);lia))in Eq;lia.
Qed.
End QamO.

Module QcfP.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44.
Import Qk3 Qjd.
Import QsR Qbd QcBQ QbV3 Qvx QZa.
Definition YbK9:=site[right_seq;right_seq;right_seq;left_seq]YYw.
Definition YcZ7:=match YbK9 with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Lemma YjWh {F} (s:state 64 F)key d:Ya s(strlit "key")key ->Ya s(strlit "d")d ->
eval s YcZ7=option_map(fun bit:bool=>ValWord(if bit then(n2w 0:word 64)else n2w 1))(Yc6 s key d).
Proof.
intros K D;set(u:=set_var(strlit "b")(ValWord d)s).
pose proof(YeDB u key d ltac:(apply Yav;[discriminate|exact K]) (YaS _ _ _))as Old.
change(Yc6 u key d)with(Yc6 s key d)in Old;rewrite <-Old.
let guard:=eval cbv[YcZ7 YbK9 site YYw Yus Yo7 Yka Yh guestFn_htab_set panLang.body]in YcZ7 in change YcZ7 with guard.
cbn[YcVt YdCy YcJI Yd5C eval extra.OPT_MMAP].
assert(K':Ya u(strlit "key")key)by(apply Yav;[discriminate|exact K]).
assert(B':Ya u(strlit "b")d)by apply YaS.
rewrite K,D,K',B';reflexivity.
Qed.
Import Qea QaF QbMP QN QgP.
Definition YbVZ off key:=Store(YGC(strlit "ni")(n2w off))(Var Local key).
Lemma YhdE {F} (s t:state 64 F)nodes ni l h kl kh:
YbJ nodes ni(n2w 8)<>YbJ nodes ni(n2w 16) ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s kl l ->Ya s kh h ->
evaluate(Seq(YbVZ 8 kl)(YbVZ 16 kh),s)=(None,t) ->
Yfa t nodes ni 8 l /\Yfa t nodes ni 16 h.
Proof.
intros Apart B I L H Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YbVZ 8 kl,s))as[[r|]u]eqn:First;[discriminate Run|].
destruct(YbE s u _(Var Local kl)_ _(YBj s _ _ _ _ B I)L First)as(_ & Hit & _).
pose proof(proj1(Ybi _ _ _ _ First))as Loc.
assert(Keep:forall k v,Ya s k v ->Ya u k v)by(unfold Ya;intros;rewrite Loc;assumption).
destruct(YbE u t _(Var Local kh)_ _(YBj u _ _ _ _(Keep _ _ B)(Keep _ _ I)) (Keep _ _ H)Run)
as(_ & High & Other);split;[unfold Yfa;rewrite Other by exact Apart;exact Hit|exact High].
Qed.
Theorem YjWi {F} (s t:state 64 F)nodes ni nl n key d:
YbJ nodes ni(n2w 8)<>YbJ nodes ni(n2w 16) ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->
Ya s(strlit "key")key ->Ya s(strlit "d")d ->evaluate(YbK9,s)=(None,t) ->
exists side:bool,Yc6 s key d=Some side /\
Yfa t nodes ni 8(if side then n else nl) /\Yfa t nodes ni 16(if side then nl else n).
Proof.
intros Apart B I L N K D Run.
change(evaluate(If YcZ7(Seq(YbVZ 8(strlit "nl"))(YbVZ 16(strlit "n")))
(Seq(YbVZ 8(strlit "n"))(YbVZ 16(strlit "nl"))),s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YjWh s key d K D)in Run.
destruct(Yc6 s key d)as[[|]|];[exists true|exists false|discriminate Run];split;try reflexivity.
- exact(YhdE _ _ _ _ _ _ _ _ Apart B I N L Run).
- exact(YhdE _ _ _ _ _ _ _ _ Apart B I L N Run).
Qed.
End QcfP.

Module QcTh.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QbMP Qvx.
Import QbV3 QZa QHa.
Import QcfP Q2V Qhj.
Definition Yc1h:=sequence_prefix 3 YYw.
Lemma YiGA {F} (s t:state 64 F)ret:
evaluate(YYw,s)=(Some(panSem.Return ret),t) ->
exists u v,evaluate(Yc1h,s)=(None,u) /\evaluate(YbK9,u)=(None,v) /\
evaluate(YaDc,v)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite <-(YfLX 3 YYw s)in Run.
destruct(Ydl Yc1h(Seq YbK9 YaDc)s t ret
(YK8(fun _=>false)(fun _=>False)ltac:(intros;discriminate)Yc1h eq_refl)Run)as(u & Prep & Next).
destruct(Ydl YbK9 YaDc u t ret
(YK8(fun _=>false)(fun _=>False)ltac:(intros;discriminate)YbK9 eq_refl)Next)as(v & Orient & End).
exists u,v;auto.
Qed.
Theorem Yj5Q {F} (s t:state 64 F)tab nodes ni nl n p:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yc1h,s)=(None,t) ->locals t=locals s /\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(firstn 3(YOz tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)(firstn 3 Yas9) ->exists dest w,eval u a=Some(ValWord dest) /\Ya u k w /\List.In(dest,w)(firstn 3(YOz tab nodes ni nl n p))).
{
intros u a k Loc In;unfold Yas9 in In;cbn[firstn List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply YBj;apply B;eassumption|apply Ybc;apply B;exact T]|split;[apply B;eassumption|unfold YOz;cbn[firstn List.In];tauto]].
}
destruct(YdU6 Yc1h(firstn 3 Yas9)eq_refl s t _ _ Facts Run)as(Mem & Loc);auto.
Qed.
Theorem publication_frame {F} (s t:state 64 F)tab nodes ni nl n p ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(YaDc,s)=(Some(panSem.Return ret),t) ->(forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(skipn 7(YOz tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)(skipn 7 Yas9) ->exists dest w,eval u a=Some(ValWord dest) /\Ya u k w /\List.In(dest,w)(skipn 7(YOz tab nodes ni nl n p))).
{
intros u a k Loc In;unfold Yas9 in In;cbn[skipn List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply YBj;apply B;eassumption|apply Ybc;apply B;exact T]|split;[apply B;eassumption|unfold YOz;cbn[skipn List.In];tauto]].
}
destruct(YdU6 YaDc(skipn 7 Yas9)eq_refl s t _ _ Facts Run)as(Mem & Loc);exact Mem.
Qed.
End QcTh.

Module Qami.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QbMP Qvx.
Import QbV3 QZa QHa.
Import QcfP Q2V Qhj.
Import alignment.
Import QcTh QcfP Qjd Qk3 QaP.
Definition YaK9(key d:word 64):=byte_align(key+n2w(w2n d/8))%w.
Theorem YjWk {F} (s t:state 64 F)tab nodes order cap ni nl n p key d ret:
YlR tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->YaK9 key d<>YbJ nodes j(n2w 0)) ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(YYw,s)=(Some(panSem.Return ret),t) ->
exists side:bool,Yc6 s key d=Some side /\Yfa t nodes ni 8(if side then n else nl) /\Yfa t nodes ni 16(if side then nl else n).
Proof.
intros(Hdr & Room & Lim)BI BP Diff Away T Ns I L N P K D Run.
destruct(YiGA _ _ _ Run)as(u & v & Prep & Written & Pub).
destruct(Yj5Q _ _ _ _ _ _ _ _ T Ns I L N P Prep)as(Loc & Frame).
assert(B:forall k w,Ya s k w ->Ya u k w)by(unfold Ya;intros;rewrite Loc;assumption).
assert(Same:memory u(YaK9 key d)=memory s(YaK9 key d)).
{ destruct(Frame(YaK9 key d))as[Eq|(w & Val & In)];[exact Eq|exfalso].
unfold YOz in In;cbn[firstn List.In]in In;repeat destruct In as[Eq|In];try contradiction;
apply(f_equal fst)in Eq;cbn[fst]in Eq;match type of Eq with YbJ _ ?j _=_=>apply(Away j);[auto|symmetry;exact Eq]end. }
assert(Bit:Yc6 u key d=Yc6 s key d).
{ unfold Yc6,Yg7,mem_load_byte;fold(YaK9 key d);rewrite Same.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dom & _ & End & _);rewrite Dom,End;reflexivity. }
assert(Apart:YbJ nodes ni(n2w 8)<>YbJ nodes ni(n2w 16))
by(intro Eq;destruct(YagN nodes order cap ni ni 8 16 Room BI BI eq_refl eq_refl Eq);discriminate).
destruct(YjWi _ _ _ _ _ _ _ _ Apart(B _ _ Ns)(B _ _ I)(B _ _ L)(B _ _ N)(B _ _ K)(B _ _ D)Written)
as(side & Selected & Left & Right).
assert(Keep:forall k w,framed k YbK9=true ->Ya s k w ->Ya v k w).
{ intros k w Safe Val;unfold Ya;rewrite(Ybl _ _ Safe _ _ _ Written Logic.I);apply B;exact Val. }
pose proof(publication_frame _ _ _ _ _ _ _ _ _(Keep _ _ eq_refl T)(Keep _ _ eq_refl Ns)(Keep _ _ eq_refl I)
(Keep _ _ eq_refl L)(Keep _ _ eq_refl N)(Keep _ _ eq_refl P)Pub)as Last.
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Stable:forall off,off=8 \/off=16 ->memory t(YbJ nodes ni(n2w off))=memory v(YbJ nodes ni(n2w off))).
{ intros off Bound;destruct(Last(YbJ nodes ni(n2w off)))as[Eq|(w & Val & In)];[exact Eq|exfalso].
unfold YOz in In;cbn[skipn List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
- apply(Yyl tab nodes cap ni(n2w off)56 Sep BI);[destruct Bound as[->| ->];reflexivity|reflexivity|exact Eq].
- destruct(YagN nodes order cap p ni 8 off Room BP BI eq_refl ltac:(lia)Eq);congruence.
- destruct(YagN nodes order cap p ni 16 off Room BP BI eq_refl ltac:(lia)Eq);congruence. }
exists side;rewrite <-Bit;split;[exact Selected|unfold Yfa;rewrite !Stable by auto;auto].
Qed.
End Qami.

Module QcpI.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP.
Import Q27 Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.




Import Q0N Q8k QkU Qk3.
Import QIC QiL.
Import QJ1 Q3Z.
Definition Ybzj ni nl n witness(i:word 64):=
if decide(i=ni)then n else if decide(i=nl)then witness else i.
Lemma Yh09 field tag bits i j k:
child_path field tag bits i j ->child_path field tag bits j k ->child_path field tag bits i k.
Proof. intros A;induction A;intro B;[exact B|eapply below_child;[eassumption|eassumption|apply IHA;exact B]]. Qed.
Section Projection.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=Ymu tag ni nl d bits.
Let proj:=Ybzj ni nl n witness.
Hypothesis tree:Yqv s old bits live tag.
Hypothesis newtree:Yqv t nodes bits(YkM live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i(b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=YjY s old i off in let next:=YjY t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis Ya0m:forall b:bool,let c:=YjY t nodes ni(if b then 16 else 8)in c=n \/c=nl.
Lemma Yb69 i:live i ->proj i=i.
Proof. intros V;unfold proj,Ybzj;repeat destruct(decide _);subst;intuition. Qed.
Lemma YeTI:proj ni=n.
Proof. unfold proj,Ybzj;destruct(decide _);congruence. Qed.
Lemma Ykis:proj nl=witness.
Proof. unfold proj,Ybzj;repeat destruct(decide _);congruence. Qed.
Lemma Ydco i:live i ->post i=tag i.
Proof. intros V;unfold post,Ymu;repeat destruct(decide _);subst;intuition. Qed.
Lemma Ydm4 {H} (u:state 64 H)arr limit valid disc i(b:bool):
Yqv u arr limit valid disc ->valid i ->disc i<>limit ->
let c:=YjY u arr i(if b then 16 else 8)in valid c /\w2n(disc i)<w2n(disc c).
Proof.
intros O V N;destruct(O i V)as(_ & _ & E);destruct(E N)as(l & h & EL & EH & VL & VH & LL & LH).
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _(proj1 EH))|rewrite(link_value _ _ _ _ _(proj1 EL))];auto.
Qed.
Theorem YgHg i j:below t nodes post bits i j ->YkM live ni nl i ->
YkM live ni nl j /\below s old tag bits(proj i)(proj j) /\(live i ->j=nl ->w2n(tag i)<w2n d).
Proof.
intro Path;induction Path as[v|v b c leaf Internal Edge Rest IH].
- intro V;split;[exact V|split;[apply below_self|intros L ->;contradiction]].
- intro V;pose proof(Ydm4 t nodes bits _ post v b newtree V Internal)as(CV & Rise);rewrite Edge in CV,Rise.
destruct(IH CV)as(End & Project & Rank);split;[exact End|].
destruct V as[Old|[Eq|Eq]].
+ assert(N:tag v<>bits)by(rewrite <-(Ydco v Old);exact Internal).
pose proof(Ydm4 s old bits live tag v b tree Old N)as(LC & OC).
destruct(edges v b Old N)as[Same|(New & From)].
* rewrite <-Edge,Same in Project,Rank;rewrite(Yb69 _ LC)in Project.
split;[rewrite(Yb69 _ Old);eapply below_child;[exact N|reflexivity|exact Project]|intros _ Last;specialize(Rank LC Last);lia].
* rewrite <-Edge,New,YeTI in Project;split.
-- rewrite(Yb69 _ Old);eapply below_child;[exact N|exact From|exact Project].
-- intros _ _;rewrite <-Edge,New,(Ydco _ Old)in Rise;unfold post,Ymu in Rise;destruct(decide(ni=ni));[exact Rise|congruence].
+ subst v;split;[rewrite YeTI|intros L;contradiction].
destruct(Ya0m b)as[E|E];rewrite <-Edge,E in Project.
* rewrite(Yb69 _ sub)in Project;exact Project.
* rewrite Ykis in Project;eapply Yh09;[exact located|exact Project].
+ subst v;exfalso;apply Internal;unfold post,Ymu;repeat destruct(decide _);congruence.
Qed.
End Projection.
End QcpI.

Module Qdip.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP.
Import Q27 Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.




Import Q0N Q8k QkU Qk3.
Import QIC QiL.
Import QJ1 Q3Z.
Import QcpI.
Section Partitions.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=Ymu tag ni nl d bits.
Let proj:=Ybzj ni nl n witness.
Hypothesis tree:Yqv s old bits live tag.
Hypothesis newtree:Yqv t nodes bits(YkM live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i(b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=YjY s old i off in let next:=YjY t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis Ya0m:forall b:bool,let c:=YjY t nodes ni(if b then 16 else 8)in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:YRa s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->Yc6 t(new_stored x)q=Yc6 s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->Yc6 t(new_stored nl)q=Yc6 s(stored witness)q.
Let image_path:=YgHg s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges Ya0m.
Variable side:bool.
Hypothesis partition:YMv s old live tag stored bits.
Hypothesis new_bit:Yc6 t(new_stored nl)d=Some side.
Hypothesis opposing:forall x,tag x=bits ->below s old tag bits n x ->Yc6 s(stored x)d=Some(negb side).
Hypothesis orient:forall b:bool,YjY t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n).
Lemma Ylxk field disc(limit i j:word 64):disc i=limit ->child_path field disc limit i j ->j=i.
Proof. intros Leaf Path;inversion Path;congruence. Qed.
Theorem YlgK:YMv t nodes(YkM live ni nl)post new_stored bits.
Proof.
intros i b x V Internal Leaf Path.
pose proof(Ydm4 t nodes bits _ post i b newtree V Internal)as(LC & Rise).
set(c:=YjY t nodes i(if b then 16 else 8))in *.
destruct(image_path c x Path LC)as(LX & AX & RX).
assert(Tni:post ni=d)by(unfold post,Ymu;destruct(decide _);congruence).
assert(Tnl:post nl=bits)by(unfold post,Ymu;repeat destruct(decide _);congruence).
assert(Pni:proj ni=n)by exact(YeTI ni nl n witness).
assert(Pnl:proj nl=witness)by(unfold proj,Ybzj;repeat destruct(decide _);congruence).
assert(TO:forall j,live j ->post j=tag j)by exact(Ydco old bits ni nl n witness d live tag fresh free).
assert(PO:forall j,live j ->proj j=j)by exact(Yb69 old ni nl n witness live fresh free).
change(below s old tag bits(proj c)(proj x))in AX.
destruct V as[Old|[->| ->]].
- rewrite(TO i Old)in Internal,Rise|-*.
pose proof(Ydm4 s old bits live tag i b tree Old Internal)as(CO & Inc).
assert(Port:proj c=YjY s old i(if b then 16 else 8)).
{ destruct(edges i b Old Internal)as[Same|(New & From)];[fold c in Same|fold c in New].
- rewrite Same;apply PO;exact CO.
- rewrite New,Pni;congruence. }
rewrite Port in AX.
pose proof(proj1(proj2(newtree c LC)))as Limit.
assert(Rank:x=nl ->w2n(tag i)<w2n d).
{ intro Last;assert(Full:below t nodes post bits i nl)by(rewrite <-Last;eapply below_child;[rewrite(TO i Old);exact Internal|reflexivity|exact Path]).
exact(proj2(proj2(image_path i nl Full(or_introl Old)))Old eq_refl). }
destruct LX as[L|[->| ->]].
+ rewrite(TO x L)in Leaf;rewrite(PO x L)in AX;rewrite(old_key x(tag i)L Leaf ltac:(lia));exact(partition i b x Old Internal Leaf AX).
+ rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia.
+ rewrite Pnl in AX;rewrite(new_key _(Rank eq_refl));exact(partition i b witness Old Internal witness_leaf AX).
- rewrite Tni;assert(C:c=(if Bool.eqb b side then nl else n))by apply orient.
destruct(Bool.eqb b side)eqn:Test.
+ apply Bool.eqb_prop in Test;subst b;rewrite C in Path.
assert(X:x=nl)by(exact(Ylxk _ _ _ _ _ Tnl Path));subst x;exact new_bit.
+ assert(B:b=negb side)by(destruct b,side;cbn in *;try reflexivity;discriminate).
assert(X:x<>nl)by(intro E;rewrite C in RX;specialize(RX sub E);lia).
destruct LX as[L|[E|E]];[|subst x;rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia|contradiction].
rewrite(TO x L)in Leaf;rewrite C,(PO n sub),(PO x L)in AX;pose proof(proj1(proj2(tree n sub)))as Limit.
rewrite(old_key x d L Leaf ltac:(lia)),B;exact(opposing x Leaf AX).
- contradiction.
Qed.
End Partitions.
End Qdip.

Module Qdiq.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP.
Import Q27 Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.




Import Q0N Q8k QkU Qk3.
Import QIC QiL.
Import QJ1 Q3Z.
Import QcpI.
Section Prefix.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=Ymu tag ni nl d bits.
Let proj:=Ybzj ni nl n witness.
Hypothesis tree:Yqv s old bits live tag.
Hypothesis newtree:Yqv t nodes bits(YkM live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i(b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=YjY s old i off in let next:=YjY t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis Ya0m:forall b:bool,let c:=YjY t nodes ni(if b then 16 else 8)in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:YRa s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->Yc6 t(new_stored x)q=Yc6 s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->Yc6 t(new_stored nl)q=Yc6 s(stored witness)q.
Let image_path:=YgHg s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges Ya0m.
Lemma YdNK x q:YkM live ni nl x ->post x=bits ->w2n q<w2n bits ->(x=nl ->w2n q<w2n d) ->
tag(proj x)=bits /\Yc6 t(new_stored x)q=Yc6 s(stored(proj x))q.
Proof.
intros[V|[->| ->]]Leaf Small Limit.
- assert(P:proj x=x)by(apply(Yb69 old ni nl n witness live fresh free);assumption).
assert(T:post x=tag x)by(apply(Ydco old bits ni nl n witness d live tag fresh free);assumption).
rewrite P;rewrite T in Leaf;split;[exact Leaf|apply old_key;assumption].
- pose proof(proj1(proj2(tree n sub)))as N;unfold post,Ymu in Leaf;destruct(decide(ni=ni));[rewrite Leaf in cut;lia|contradiction].
- assert(P:proj nl=witness)by(unfold proj,Ybzj;repeat destruct(decide _);congruence).
rewrite P;split;[exact witness_leaf|apply new_key;apply Limit;reflexivity].
Qed.
Theorem YlgL:YRa t nodes(YkM live ni nl)post new_stored bits.
Proof.
intros i x y V X Y PX PY q Q.
destruct(image_path i x PX V)as(LX & AX & RX);destruct(image_path i y PY V)as(LY & AY & RY).
pose proof(proj1(proj2(newtree i V)))as Bound.
destruct V as[Old|[->| ->]].
- assert(T:post i=tag i)by(apply(Ydco old bits ni nl n witness d live tag fresh free);assumption).
rewrite T in Q;assert(P:proj i=i)by(apply(Yb69 old ni nl n witness live fresh free);assumption).
change(below s old tag bits(proj i)(proj x))in AX;change(below s old tag bits(proj i)(proj y))in AY;rewrite P in AX,AY.
destruct(YdNK x q LX X ltac:(rewrite T in Bound;lia)ltac:(intros E;specialize(RX Old E);lia))as(TX & KX).
destruct(YdNK y q LY Y ltac:(rewrite T in Bound;lia)ltac:(intros E;specialize(RY Old E);lia))as(TY & KY).
rewrite KX,KY;exact(old_prefix i(proj x)(proj y)Old TX TY AX AY q Q).
- assert(T:post ni=d)by(unfold post,Ymu;destruct(decide _);congruence).
rewrite T in Q,Bound;change(below s old tag bits(proj ni)(proj x))in AX;change(below s old tag bits(proj ni)(proj y))in AY;
assert(P:proj ni=n)by(unfold proj,Ybzj;destruct(decide _);congruence);rewrite P in AX,AY.
destruct(YdNK x q LX X ltac:(lia)ltac:(auto))as(TX & KX);destruct(YdNK y q LY Y ltac:(lia)ltac:(auto))as(TY & KY).
rewrite KX,KY;apply(old_prefix n(proj x)(proj y)sub TX TY AX AY q);lia.
- assert(T:post nl=bits)by(unfold post,Ymu;repeat destruct(decide _);congruence).
assert(Same:forall z,below t nodes post bits nl z ->z=nl)by(intros z Path;inversion Path;subst;congruence).
rewrite(Same x PX),(Same y PY);reflexivity.
Qed.
End Prefix.
End Qdiq.

Module Qdir.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QiL.
Import Q27 Q2V.
Import QcBO QcpF QcpE QIC QYB QgP.
Theorem YiEy {F} (s t:state 64 F)tab nodes order cap ni nl n p bits live tag ret:
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Yqv s nodes bits live tag ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->~live ni ->
(live p ->YlN s nodes p n) ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
forall i(b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=YjY s nodes i off in let next:=YjY t nodes i off in next=c \/(next=ni /\c=n).
Proof.
intros Range BI BL BN BP Tree Bound NZ Fresh Parent T Read I L N P Run i b Live Internal.
destruct(Tree i Live)as(_ & _ & Children);destruct(Children Internal)as(l & h & Left & Right & _).
assert(O:forall off c,(off=8 \/off=16) ->Ykm s nodes i off c ->
YjY t nodes i off=c \/(YjY t nodes i off=ni /\ c=n)).
{ intros off c Port V;destruct(N.eq_dec(w2n i)(w2n p))as[E|Other].
- assert(Eq:i=p)by(apply word_eq_w2n;exact E);subst i.
destruct(YeBo s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(intros Eq;apply Fresh;rewrite <-Eq;exact Live)
(NZ p Live)T Read I L N P Left Run)as(_ & Written).
specialize(Written off Port);destruct(decide(off=YasE l n))as[Hit|Miss].
+ right;split;[apply(link_value _ _ _ _ _ Written)|].
destruct(Parent Live)as[EL|EH];unfold YasE in Hit;
destruct(decide(l=n))as[Same|Diff];subst off;unfold Ykm,Yfa in *;intuition congruence.
+ left;apply(link_value _ _ _ _ _);unfold Yfa;rewrite Written;exact(proj1 V).
- destruct(Ygtu s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP(Bound i Live)ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact Live)Port V T Read I L N P Run)as[Same|(Eq & _)].
+ left;exact(link_value _ _ _ _ _(proj1 Same)).
+ contradiction Other;rewrite Eq;reflexivity. }
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _(proj1 Right));apply O;[auto|exact Right]|rewrite(link_value _ _ _ _ _(proj1 Left));apply O;[auto|exact Left]].
Qed.
End Qdir.

Module QamE.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QbMP Qvx.
Import QbV3 QZa QHa.
Import QcfP Q2V Qhj.
Import alignment.
Import QcTh QcfP Qjd Qk3 QaP.
Import Qami.
Theorem YjWj {F} (s t:state 64 F)tab nodes order cap ni nl n p key d ret:
YlR tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->YaK9 key d<>YbJ nodes j(n2w 0)) ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
exists side:bool,Yc6 s key d=Some side /\Yfa t nodes ni 8(if side then n else nl) /\Yfa t nodes ni 16(if side then nl else n).
Proof.
intros Range BI BP Fresh Away T Read I L N P K D Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(YeB 40))YYw,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
exact(YjWk mid t tab nodes order cap ni nl n p key d ret Range BI BP Fresh Away
ltac:(apply Yav;[discriminate|exact T])ltac:(apply YaS)
ltac:(apply Yav;[discriminate|exact I])ltac:(apply Yav;[discriminate|exact L])
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])
ltac:(apply Yav;[discriminate|exact K])ltac:(apply Yav;[discriminate|exact D])Run).
Qed.
End QamE.

Module QamP.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP.
Import Q27 Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.




Import Q0N Q8k QkU Qk3.
Import QIC QiL.
Import QJ1 Q3Z.
Import QcpI.
Import Qdip Qdiq QYB Qdir Qami QamE QagC Q2w.
Theorem YeZA {F} (s t:state 64 F)tab nodes ord cap bits ni nl n p witness d key live tag stored side ret:
let post:=Ymu tag ni nl d bits in
Yqv s nodes bits live tag ->Yqv t nodes bits(YkM live ni nl)post ->
~live ni ->~live nl ->ni<>nl ->ni<>p ->live n ->below s nodes tag bits n witness ->tag witness=bits ->w2n d<w2n(tag n) ->
(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->(live p ->YlN s nodes p n) ->
YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->
Yc6 s key d=Some side ->Yc6 s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s(stored nl)q=Yc6 s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->Yc6 s(stored x)d=Some(negb side)) ->
YlR tab nodes ord cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
YaiJ tab nodes cap(YaK9 key d) ->
(forall i q,w2n i<=cap ->w2n q<w2n bits ->YaiJ tab nodes cap(YaK9(stored i)q)) ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->
Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
YMv t nodes(YkM live ni nl)post stored bits /\YRa t nodes(YkM live ni nl)post stored bits.
Proof.
intros post Tree New Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Parent Part Prefix Query NewBit Earlier Opp Range BI BL BP Away Safe T Read I L N P K D Run.
pose proof(Bounds n Sub)as BN;pose proof(proj1(proj2(Tree n Sub)))as Limit.
pose proof(YiEy s t tab nodes ord cap ni nl n p bits live tag ret Range BI BL BN BP Tree Bounds NZ Fresh Parent T Read I L N P Run)as Edges.
destruct(YjWj s t tab nodes ord cap ni nl n p key d ret Range BI BP NP
ltac:(intros j Cases;apply(proj2 Away j 0);[destruct Cases as[->|[->| ->]];assumption|reflexivity])
T Read I L N P K D Run)as(b & Val & Left & Right);rewrite Query in Val;injection Val as <-.
assert(Orient:forall b:bool,YjY t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n)).
{ intros b;destruct b,side;cbn;apply link_value;assumption. }
assert(Split:forall b:bool,let c:=YjY t nodes ni(if b then 16 else 8)in c=n \/c=nl).
{ intro b;cbn zeta;rewrite Orient;destruct(Bool.eqb b side);auto. }
assert(Keep:forall i q,w2n i<=cap ->w2n q<w2n bits ->Yc6 t(stored i)q=Yc6 s(stored i)q).
{ intros i q B Q;unfold Yc6;rewrite(YkF1 s t tab nodes cap ni nl n p ret BI BL BN BP T Read I L N P Run _(Safe i q B Q));reflexivity. }
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Yc6 t(stored i)q=Yc6 s(stored i)q)by(intros;apply Keep;auto).
assert(NewPrefix:forall q,w2n q<w2n d ->Yc6 t(stored nl)q=Yc6 s(stored witness)q)by(intros q Q;rewrite Keep by lia;auto).
split.
- exact(YlgK s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Cut Leaf Old NewPrefix side Part ltac:(rewrite Keep by lia;exact NewBit)Opp Orient).
- exact(YlgL s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Prefix Cut Leaf Old NewPrefix).
Qed.
End QamP.

Module Qah6.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.
Import Qc9 QamO QwW QwX Q54 Qami Qfu QamP QamE.
Theorem YgH0 {F} (s t:state 64 F)tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YaBR s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->
Yc6 s key d=Some side ->Yc6 s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s(stored nl)q=Yc6 s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->Yc6 s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YHk tab order cap key size ->w2n key+size<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->Ya s(strlit "d")d ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size(pos+n2w 1)%w cap(YkM live ni nl)(Ymu tag ni nl d bits)stored.
Proof.
intros bits stored(Layout & (Root & Tree & TL & Back & Entries) & Parent & TI & D8 & D16)NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(YjY s nodes nl 16)<=cap)by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(YcRO s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run)as Done.
pose proof Layout as(Ranges & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as(Ordered & _ & Bounds & _);pose proof Done as(_ & _ & _ & _ & _ & _ & _ & (NewTree & _) & _).
pose proof Ranges as(Hdr & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap)by(destruct Parent as[(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p)by(destruct Parent as[(-> & _)|(V & _)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->YlN s nodes p n)by(intro V;destruct Parent as[(Z & _)|(_ & _ & H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->YaiJ tab nodes cap(YaK9(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzo;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j)by(apply Yzo;pose proof(w2n_lt nodes);nia).
change(YaiJ tab nodes cap(byte_align(byte_offset(stored i)j)));apply(Ybty _ _ _ _ _ Ranges);lia. }
assert(Away:YaiJ tab nodes cap(YaK9 key d)).
{ pose proof(proj1(proj2(Ordered n Sub)))as Bound;change(w2n(tag n)<=w2n bits)in Bound.
assert(B:w2n d/8<size)by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(YcaD tab nodes order cap key size Ranges Above SR(w2n d/8)B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(YeZA s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))I L N P K D Run)].
Qed.
Theorem Yk7A {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->Ydj s tab(n2w 0)nl cap stride ->
YIN s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Y2k t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges & Low & Room & _ & Width & _);pose proof Ranges as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite Yzo by(pose proof(w2n_lt nodes);nia);unfold YHk,YanC in Above;nia. }
pose proof(YfgN s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(YcaD tab nodes order cap key size Ranges Above SR j J)))64);lia)
M T V Head B Pos Lay Run)as Copy.
destruct(YaSu s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run)as(Keep & _).
pose proof Tree as(O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:YIN t nodes root bits cap live tag).
{ apply(Y0j s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold YjY;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Yc6 t(stored i)q=Yc6 s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(Ya6t s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
split;[rewrite(YlGm s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above SR Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path & Leaf & _);destruct(Yay6 s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qah6.

Module Qaih.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.
Theorem Yf1x {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzb s tab ni size stride keys nodes order count cap ->YMK s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
Y2k s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YHk tab order cap key size ->w2n key+size<=dimword 64 ->
YC0 s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root & Tree & TL & Back & Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts & Query & NewBit & Earlier)Room Width Above SR Head Code Bit T L N P K Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Layout as(Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo & NR & OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbJ nodes ni(n2w off))).
{ intros off Test;apply(Yd3I entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl Head Ix Ns Call);cbn[List.In];intuition congruence. }
destruct(Ycdj entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call)as(-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yzb pre tab ni size stride keys nodes order count cap)by exact(YbtQ s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_ & Top & Bounds & _).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YaBR pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD & Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val & DomL);split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v & E & Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(YfgM entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call)as Bytes.
pose proof Ranges as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->Yc6 pre(stored i)q=Yc6 s(stored i)q).
{ intros i q B Q;change(Yc6 pre)with(Yc6 z);unfold Yc6;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzo;pose proof(w2n_lt nodes);nia).
apply(Ybty _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite Yzo by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold YjY;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(Ya6t s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness)by(exact(proj1(Yay6 pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored).
apply(YgH0 pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Yc6 z key d=Some side);unfold Yc6;rewrite Bytes;[exact Query|apply(proj1(proj2(YcaD tab nodes order cap key size Ranges Above SR(w2n d/8)ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(Yc6 pre(stored nl)q=Yc6 pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact L].
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- apply Yav;[discriminate|exact K].
- apply Yav;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qaih.

Module QahP.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Theorem Yf1J {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay(Ranges & _ & _ & _ & _ & _ & Root & Tree & Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> & Gl & Next & Layout).
destruct(YbsC entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag & E1 & Back).
destruct(YaSu entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YC0 pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YMK pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbR8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf & E & Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Yk7A entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & _ & KeyRoom & _ & Width & _).
change(YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored).
exact(Yf1x pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(YZS pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia)ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia)LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yav;[discriminate|exact Bit])ltac:(apply Yav;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])ltac:(apply Yav;[discriminate|exact K])Tail).
Qed.
End QahP.

Module QBA.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import Qc9 Qbji Qaar Qki Qbfy.
Definition fresh_layout {F} (s:state 64 F)tab keys nodes order pos size stride cap next:=
YdP s tab keys nodes order pos size stride cap /\Ydj s tab(n2w 0)next cap stride.
Lemma YbRU {F} (s t:state 64 F)tab keys nodes order pos size stride cap next:
(forall off w,off<88 ->off<>56 ->Yaj s tab off w ->Yaj t tab off w) ->
fresh_layout s tab keys nodes order pos size stride cap next ->fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Keep((R & Low & Hi & P & W & Len & Str & K & Ns & Count & Ord) & Head).
split;[unfold YdP;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|].
intros off w Cases;change(Yaj t tab off w);apply Keep;[| |apply Head;exact Cases];destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia.
Qed.
Lemma Yeal {F} (s t:state 64 F)tab keys nodes order pos size stride cap ni d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros(Layout & Head)BI Code T Bit Run;pose proof Layout as(R & Low & Hi & Pos & W & Len & Str & K & Ns & Count & Ord).
pose proof R as(Lo & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(Ix:w2n ni<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]).
assert(H:YC0 s tab ni(n2w cap))by(intros off w Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
destruct(Ya08 s t tab nodes ni(n2w cap)d ret Code T Bit H Ix Ns Run)as(-> & Cells).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Raw:forall off,off<88 ->Yj t tab off=if decide(off=64)then Word(ni+n2w 1)%w else Yj s tab off).
{ intros off Small;unfold Yj;rewrite Cells,YUG.
- destruct(decide(off=64))as[->|Ne];destruct(decide _);try congruence;exfalso;apply Ne;apply Ydg in e;[exact e|change(off<18446744073709551616);lia|reflexivity].
- intros(k & In & Eq);apply(Yyl tab nodes cap ni(n2w k)off Sep BI ltac:(cbn[List.In]in In;rewrite w2n_n2w,N.mod_small;[lia|change(k<18446744073709551616);lia])ltac:(lia));exact Eq. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Keep:forall off w,off<88 ->off<>64 ->Yaj s tab off w ->Yaj t tab off w).
{ intros off w Small Diff(D & Old);split;[rewrite Dom;exact D|rewrite Raw by lia;destruct(decide _);congruence]. }
split;[reflexivity|split;[unfold YdP;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|]].
intros off w Cases;change(Yaj t tab off w);destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Keep;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dom;exact(proj1(Head 64 ni(or_intror(or_introl eq_refl))))|rewrite Raw by lia;reflexivity].
Qed.
End QBA.

Module QbV5.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import QBA Qc9.
Theorem YgcF {F} (s t:state 64 F)tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yeal entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call)as(-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof New as((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes))by(exact(Ydn pre tab 40 nodes Tp(proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k YbJl ->exists i,Ya pre k i /\w2n i<=cap).
{ intros k[<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply YaS|exact BI].
- exists nl;split;[apply Yav;[discriminate|exact L]|exact BL].
- exists n;split;[apply Yav;[discriminate|exact N]|exact BN].
- exists p;split;[apply Yav;[discriminate|exact P]|exact BP]. }
change(fresh_layout fin tab keys nodes order pos size stride cap(ni+n2w 1)%w).
apply(YbRU pre fin);[|exact New].
intros off w Small Keep Slot;exact(YdRl pre fin tab nodes order cap w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End QbV5.

Module Qaii.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qbfy QKv QBA QbV5.
Theorem YcnC {F} (s t:state 64 F)tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order(pos+n2w 1)%w size stride cap((next+n2w 1)+n2w 1)%w.
Proof.
intros(Lay & Head)Room Pos BN BP M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(YgcF pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)BI ltac:(lia)BN BP(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Tail).
Qed.
Lemma Ycmu {F} (s t:state 64 F)tab keys nodes order pos size stride cap next leaf value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n leaf<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->
eval s(Var Local(strlit "value"))=Some(Val value) ->evaluate(YPV,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Layout B T L V Run;pose proof Layout as((R & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
destruct(Yhl0 s t tab nodes order cap leaf value ret R B(Ydn s tab 40 nodes T(proj1 Ns)(proj2 Ns))L V Run)as(Dom & H).
apply(YbRU s t);[|exact Layout];intros off w Small _(D & Slot);split;[rewrite Dom;exact D|rewrite H by lia;exact Slot].
Qed.
End Qaii.

Module QcfQ.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Qaas QHy Q8k QkU Q0N.
Import QBA Qaii.
Theorem Yk4p {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w /\ YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as(_ & KL & KR & _ & W & _);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Yawj s t Yka nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 nodes T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEY s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored).
{ apply(Yf1J u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(YdP(Yl u)tab keys nodes order pos size stride cap)|change(YFk(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(YlN(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YEY(Yl u)nodes bits live tag stored i leaf d side)|change(Yc6(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->Yc6(Yl u)key q=Yc6(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(YcnC u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(Yl u));rewrite Fr;exact M)Tu Du Vu I P Tail)as Allocator.
exists p;split.
- change(fresh_layout(Yl t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite <-Final;exact Allocator.
- change(YyW(Yl t)tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored);rewrite <-Final;exact Post.
Qed.
End QcfQ.

Module QcBT.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Import QbMS QbBW.
Import QaNg.
Import Qb1G Qac QaP.
Import QbbH.
Import QcfK QbkQ.
Definition YcSq:list(bool*N):=[(false,0);(false,8);(false,16);(false,24)].
Lemma YhzR {F} (s:state 64 F):Ya s(strlit "n")(n2w 32) ->
evaluate(Ya10,s)=evaluate(fixed_comparisons YcSq,s).
Proof.
intro N;unfold Ya10;rewrite account_comparison_shape;rewrite YahL by(rewrite YTj;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(Yca3 _ _ _ N);reflexivity]).
change cmp32 with(If(size_guard 32)(fixed_comparisons YcSq)panLang.Skip).
apply Ye6o;[apply if_one;rewrite(Yca3 _ _ _ N);reflexivity|apply Ycna].
Qed.
Theorem YkFw {F} (s t:state 64 F)a b:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s cn(n2w 32) ->
evaluate(Yh guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
Y5o s a b 32.
Proof.
intros M A B Len Run;rewrite <-Yeio in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(zero & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s)in *.
assert(AS:Ya st(strlit "a")a)by(apply Yav;[discriminate|exact A]).
assert(BS:Ya st(strlit "b")b)by(apply Yav;[discriminate|exact B]).
assert(LS:Ya st cn(n2w 32))by(apply Yav;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test YOZ)Ya10 panLang.Skip)(scan_suffix ci cn YOZ),st)=(Some(panSem.Return(ValWord(n2w 0))),fin))in Body.
apply(YaNz s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval st(alignment_test YOZ))as[[[flag]| | ]|];try discriminate Body;destruct(negb _).
- rewrite(YhzR st LS)in Body;destruct(evaluate(fixed_comparisons YcSq,st))as[[rr|]u]eqn:E;
[injection Body as -> _|contradiction(Ycna _ _ _ E)].
apply(Yet1 YcSq st u a b 32);[intros single off In;cbn[YcSq List.In]in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body;
apply(YdF9 st fin a b 0 32 M AS BS(N.le_0_l _)eq_refl(conj(YaS _ _ _)LS)Body).
Qed.
End QcBT.

Module QcTi.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Import QbMS QbBW.
Import QaNg.
Import Qb1G Qac QaP.
Import QbbH.
Import QcfK QbkQ.
Fixpoint streaming_word_checks(offs:list N) (d:N):prog 64:=
match offs with[]=>Assign Local ci(QU.increment ci(n2w d))
|off::tl=>Seq(YbNX(panLang.Load One(Ycpp(strlit "a")off))
(panLang.Load One(Ycpp(strlit "b")off)))(streaming_word_checks tl d)end.
Example word_loop_shape:word_block YOZ=streaming_word_checks[0]8.
Proof. reflexivity. Qed.
Example wide_loop_shape:wide_block YOZ=streaming_word_checks[0;8;16;24]32.
Proof. reflexivity. Qed.
Lemma Ylpq {F} offs(s t:state 64 F)a b d i size:
(forall off,List.In off offs ->off+8<=d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s ci(n2w i) ->
evaluate(streaming_word_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y5o s a b size.
Proof.
induction offs as[|off tl IH];intros Fit Room Dom A B I Run.
- cbn[streaming_word_checks]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[destruct(is_valid_value _ _ _ _)in Run|];discriminate Run.
- destruct(YeJU _ _ _ _ _ Run)as[(x & y & X & Y & Ne)|Next].
+ assert(O:off+8<=d)by(apply Fit;left;reflexivity).
exact(Yei2 s a b size(i+off)false _ _ x y Dom ltac:(change(i+off+8<=size);lia)
(YdAi _ _ _ _ _ A I)(YdAi _ _ _ _ _ B I)X Y Ne).
+ apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
Lemma YlQM {F} (body:prog 64)offs d full(s t:state 64 F)a b i size:
body=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
counter_effect ci body=Some d ->counter_effect cn body=Some 0 ->
framed(strlit "a")body=true ->framed(strlit "b")body=true ->Ylk(fun _=>false)body=true ->
(full=false ->d=1) ->size+d<dimword 64 ->mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
i<=size ->cursor s ci cn i size ->
evaluate(While(chunk_guard ci cn d full)body,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y5o s a b size.
Proof.
intros Shape Fits Inc Keep FA FB RO Unit Fit;remember(clock s)as fuel;revert s Heqfuel i.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> i Map A B Le Cur Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
rewrite(YXf _ _ _ _ _ _ _ Cur Le Fit Unit)in Run.
destruct(N.leb_spec(i+d)size)as[Room|];[|discriminate Run].
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run;
destruct(clock s=?0)eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
destruct Cur as(I & Len);pose proof(Yor _ _ _ Inc(dec_clock s)_ I)as Next.
pose proof(Yor _ _ _ Keep(dec_clock s)_ Len)as Same.
destruct(evaluate(body,dec_clock s))as[[rr|]u]eqn:Step;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as Rv End;subst;exact(Ylpq _(dec_clock s)_ _ _ _ _ _ Fits Room(proj2 Map)A B I Step).
- pose proof(@YBX F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)body RO(dec_clock s)u _(proj1 Map)Step)as Frame.
apply(YaNz s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0)in Same.
eapply(IH(clock u)ltac:(lia)u eq_refl(i+d) (YP _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+ unfold Ya;rewrite(Ybl _ _ FA _ _ _ Step Logic.I);exact A.
+ unfold Ya;rewrite(Ybl _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End QcTi.

Module Qdis.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Import QbMS QbBW.
Import QaNg.
Import Qb1G Qac QaP.
Import QbbH.
Import QcfK QbkQ.
Import QcTi.
Definition YfXn:=Seq(chunk ci cn 32(wide_block YOZ))(chunk ci cn 8(word_block YOZ)).
Lemma YhzP {F}(s:state 64 F)size:
Ya s cn(n2w size) ->n2w size<>(n2w 20:word 64) ->n2w size<>(n2w 32:word 64) ->n2w size<>(n2w 52:word 64) ->
evaluate(Ya10,s)=evaluate(YfXn,s).
Proof.
intros N A B C;unfold Ya10;rewrite account_comparison_shape,storage_comparison_shape.
change cmp32 with(If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
repeat(rewrite YahL by(rewrite YTj;[rewrite(evaluate_eqn panLang.Skip);reflexivity|
rewrite(Yca3 _ _ _ N);destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]])).
reflexivity.
Qed.
Lemma Yd5Z {F}(s u:state 64 F)block offs d i size a b r:
block=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
Yci5 d block ->framed(strlit "a")block=true ->framed(strlit "b")block=true ->Ylk(fun _=>false)block=true ->
0<d ->size+d<dimword 64 ->mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->i<=size ->cursor s ci cn i size ->
evaluate(chunk ci cn d block,s)=(r,u) ->
(r=Some(panSem.Return(ValWord(n2w 0))) ->Y5o s a b size) /\
(r=None ->mapped u /\Yl u=Yl s /\Ya u(strlit "a")a /\Ya u(strlit "b")b /\cursor u ci cn(YzR i size d)size).
Proof.
intros Shape Off Chunk Fa Fb Ro D Fit M A B Le Cur Run;split.
- intros ->;exact(YlQM block offs d true s u a b i size Shape Off(proj1 Chunk)(proj1(proj2 Chunk))
Fa Fb Ro ltac:(discriminate)Fit M A B Le Cur Run).
- intros ->;pose proof(YcLT i size d true block Le D Fit ltac:(discriminate)Chunk s Cur)as Post.
unfold chunk in Run;rewrite Run in Post. split;[exact(YP _ _ _ _ Run M)|split].
+ exact(@YBX F _(fun y=>y)(fun _=>false)ltac:(intros f Bad;discriminate Bad) (While(chunk_guard ci cn d true)block)Ro s u _(proj1 M)Run).
+ split;[unfold Ya;rewrite(Ybl(strlit "a")(While(chunk_guard ci cn d true)block)Fa _ _ _ Run Logic.I);exact A|].
split;[unfold Ya;rewrite(Ybl(strlit "b")(While(chunk_guard ci cn d true)block)Fb _ _ _ Run Logic.I);exact B|exact(proj2 Post eq_refl)].
Qed.
End Qdis.

Module Qdit.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaXD QayG.
Import Qa44 Qac Qbd QaP.
Import Qa6t.
Import Qjd.
Import alignment byte.
Import QaZF.

Import SourceSemantics Parameters.
Import QbkR.
Import QbMS QbBW.
Import QaNg.
Import Qb1G Qac QaP.
Import QbbH.
Import QcfK QbkQ.
Import QcTi Qdis QbmK QcBT.
Theorem YiIT {F}(s t:state 64 F)a b size:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->cursor s ci cn 0 size ->size+32<dimword 64 ->
evaluate(Seq YfXn(scan_suffix ci cn YOZ),s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y5o s a b size.
Proof.
intros M A B Cur Fit Run;destruct Yei5 as(Wide & Word & _).
set(wide:=chunk ci cn 32(wide_block YOZ));set(wordloop:=chunk ci cn 8(word_block YOZ)).
change(evaluate(Seq(Seq wide wordloop)(scan_suffix ci cn YOZ),s)=(Some(panSem.Return(ValWord(n2w 0))),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Seq wide wordloop))in Run;
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(wide,s))as[[r|]u]eqn:WideRun.
- injection Run as -> <-.
apply(proj1(Yd5Z s u _[0;8;16;24]32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn[List.In]in Cases;intuition subst;lia)Wide eq_refl eq_refl eq_refl ltac:(lia)Fit M A B(N.le_0_l _)Cur WideRun));reflexivity.
- destruct(proj2(Yd5Z s u _[0;8;16;24]32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn[List.In]in Cases;intuition subst;lia)Wide eq_refl eq_refl eq_refl ltac:(lia)Fit M A B(N.le_0_l _)Cur WideRun)eq_refl)
as(Mu & Frame & Au & Bu & Cu);apply(YaNz s u _ _ _ Frame).
set(i:=YzR 0 size 32)in *;assert(Le:i<=size)by(apply YaM0;lia).
destruct(evaluate(wordloop,u))as[[r|]z]eqn:WordRun.
+ injection Run as -> <-;apply(proj1(Yd5Z u z _[0]8 i size a b _ word_loop_shape
ltac:(intros off[<-|Bad];[lia|contradiction])Word eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Mu Au Bu Le Cu WordRun));reflexivity.
+ destruct(proj2(Yd5Z u z _[0]8 i size a b _ word_loop_shape
ltac:(intros off[<-|Bad];[lia|contradiction])Word eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Mu Au Bu Le Cu WordRun)eq_refl)as(Mz & Fz & Az & Bz & Cz).
apply(YaNz u z _ _ _ Fz);exact(YdF9 z t a b(YzR i size 8)size Mz Az Bz(YaM0 _ _ _ Le)ltac:(lia)Cz Run).
Qed.
Theorem YkFy {F}(s t:state 64 F)a b size:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s cn(n2w size) ->size+32<dimword 64 ->
evaluate(Yh guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y5o s a b size.
Proof.
intros M A B Len Fit Run.
destruct(N.eq_dec size 20)as[->|A20];[exact(Ycyx s t a b 20 M A B Len(or_introl eq_refl)Run)|].
destruct(N.eq_dec size 52)as[->|A52];[exact(Ycyx s t a b 52 M A B Len(or_intror eq_refl)Run)|].
destruct(N.eq_dec size 32)as[->|A32];[exact(YkFw s t a b M A B Len Run)|].
assert(No:forall k,k=20 \/k=32 \/k=52 ->n2w size<>(n2w k:word 64)).
{ intros k Keys E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616 in *;intuition subst;lia);intuition subst;lia. }
rewrite <-Yeio in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(z & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s)in *.
assert(AS:Ya st(strlit "a")a)by(apply Yav;[discriminate|exact A]).
assert(BS:Ya st(strlit "b")b)by(apply Yav;[discriminate|exact B]).
assert(LS:Ya st cn(n2w size))by(apply Yav;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test YOZ)Ya10 panLang.Skip)(scan_suffix ci cn YOZ),st)=(Some(panSem.Return(ValWord(n2w 0))),fin))in Body.
apply(YaNz s st _ _ _ eq_refl);rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval st(alignment_test YOZ))as[[[flag]| | ]|];try discriminate Body;destruct(negb _).
- apply(YiIT st fin a b size M AS BS(conj(YaS _ _ _)LS)Fit).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(YhzP st size LS(No 20 ltac:(auto)) (No 32 ltac:(auto)) (No 52 ltac:(auto)))in Body;exact Body.
- rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
exact(YdF9 st fin a b 0 size M AS BS(N.le_0_l _)ltac:(lia) (conj(YaS _ _ _)LS)Body).
Qed.
End Qdit.

Module QaRA.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX.
Import QMh QX4 QgP.

Import QbvL.
Import QaJy QayG QGK QvE QaoU QmM QZn Qac QaP.
Import Q8E Qbfy QKv.
Import Qja QbFs.
Import QbV4 QbmK QbbH QaZF.
Import QcpH Qk3.
Import QcBT.
Import Qdit.
Definition YgFq size:=size+32<dimword 64 /\size*8<dimword 64.
Theorem YjPG {F} (s t:state 64 F)a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->YgFq size ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin,w<>n2w 0 /\ evaluate(YPV,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin) \/
(exists f g d fin side,w2n d<size*8 /\Yc6 s b d=Some side /\Yc6 s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->Yc6 s b q=Yc6 s a q) /\evaluate(YG9 Yka,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros M B A Len[ByteFit BitFit]E;rewrite Yc87 in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b))in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(YZc entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s))by(apply YaYU;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s))in *.
unfold YbB2 in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body YcAc eval]in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val)by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as[[w]| | ];try discriminate Tail.
cbn[ValWord word_cmp]in Tail;destruct(bool_decide(w=n2w 0))eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(YaaP,pre)=(Some(panSem.Return ret),u))in Tail.
assert(Key:eval pre YpW=Some(ValWord a))by(unfold pre,YpW in *;cbn[eval extra.OPT_MMAP set_clock set_var set_locals locals]in *;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:Ya pre(strlit "key")b)by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply Yav;[discriminate|exact B]).
assert(Lp:Ya pre(strlit "klen")(n2w size))by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply Yav;[discriminate|exact Len]).
assert(D:Y5o entry a b size)by(exact(YkFy entry z a b size M eq_refl eq_refl eq_refl ByteFit Call)).
destruct(Ykd6 pre u(YG9 Yka)a b size ret M Bp Key Lp
BitFit(YaNz pre entry _ _ _ eq_refl D)Tail)as(d & g & fin & Small & _ & (side & Side & Opp) & Prefix & Run & Fr).
right;exists(clock cont),g,d,fin,side;split;[exact Small|split;[exact Side|split;[exact Opp|split;[intros q Q;symmetry;exact(Prefix q Q)|auto]]]].
- cbn[negb]in Tail;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
destruct(evaluate(YPV,pre))as[[rr|]fin]eqn:Up;[injection Tail as -> <-|contradiction(YddS _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|auto].
Qed.
End QaRA.

Module Qdk.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX.
Import QMh QX4 QgP.

Import QbvL.
Import QaJy QayG QGK QvE QaoU QmM QZn Qac QaP.
Import Q8E Qbfy QKv.
Import Qja QbFs.
Import QbV4 QbmK QbbH QaZF.
Import QcpH Qk3.
Import QcBT.
Import QaRA.
Definition YkQ size := (size=20 \/(size=52 \/ size=28 \/ size=60)) \/size=32.
Lemma YblM size:YkQ size ->YgFq size.
Proof. intros[[->|[->|[->| ->]]]| ->];split;reflexivity. Qed.
Lemma YbS8 size:size=20 \/size=52 ->YkQ size.
Proof. unfold YkQ;tauto. Qed.
Theorem YaEH {F} (s t:state 64 F)a b size ret:
mapped s ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord a) ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin,w<>n2w 0 /\ evaluate(YPV,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin) \/
(exists f g d fin side,w2n d<size*8 /\Yc6 s b d=Some side /\Yc6 s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->Yc6 s b q=Yc6 s a q) /\evaluate(YG9 Yka,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros M Key Address Len Width;apply(YjPG s t a b size ret M Key Address Len(YblM _ Width)).
Qed.
End Qdk.

Module QfJ.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import Q0N.
Import QcfQ Qaii QBA.
Definition YxL {F} (s:state 64 F)tab keys nodes order size stride cap pos next:=
fresh_layout s tab keys nodes order pos size stride cap next /\
exists root live tag,YyW s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
forall i,live i ->0<w2n i<w2n next.
Definition YcxV {F} (t:state 64 F)tab keys nodes order size stride cap pos next:=
YxL t tab keys nodes order size stride cap pos next \/
YxL t tab keys nodes order size stride cap(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w.
Import Qdk.
Theorem Ylu1 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->YyW s tab nodes order root size pos cap live tag stored ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->YcxV t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ycmu pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+ exists root,live,tag;split;[|exact Before];apply(YaKv fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_ & LK & KN & _ & Size & _).
apply(YcEM pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index & Part & Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YblM _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Yk4p pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(p & Layout & Post).
set(ni:=(next+n2w 1)%w)in *;set(count:=(pos+n2w 1)%w)in *.
split;[change(fresh_layout(Yl t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists(Yr2 p ni root),(YkM live ni next),(Ymu tag ni next d bits);split.
+ change(YyW(Yl t)tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored);rewrite Frame;exact Post.
+ pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.
End QfJ.

Module QhT.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import Qdk.
Theorem Ylvi {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:
YxL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YcxV t tab keys nodes order size stride cap pos next.
Proof.
intros((Lay & Head) & root & live & tag & Routed & Before)Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in *.
pose proof Routed as((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(YcxV last tab keys nodes order size stride cap pos next).
apply(Ylu1 st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdP(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YaKv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QhT.

Module QkX.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Import Qak1 QwH.
Definition Y1C(tab order:word 64)cap(cell:word 64):=
w2n cell+8<=w2n tab \/ w2n order+(cap+1)*8<=w2n cell.
Lemma Yfdw tab nodes order cap idx pos cell:
YlR tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Y1C tab order cap cell ->
~YTo nodes idx cell /\cell<>Ye8 order pos /\cell<>(tab+n2w 24)%w.
Proof.
intros(H & N & O)Ix Pos Sep;change(w2n Yy)with 2952790016 in O.
assert(Ord:w2n(Ye8 order pos)=w2n order+w2n pos*8).
{ unfold Ye8,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert(Cnt:w2n(tab+n2w 24)%w=w2n tab+24)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[|split;intro E;apply(f_equal w2n)in E;destruct Sep;lia].
intros(off & Off & E);apply(f_equal w2n)in E.
destruct Off as[<-|[<-|[<-|[<-|[]]]]];
rewrite(YqO nodes idx _ cap)in E by(first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);lia]);rewrite w2n_n2w in E;change(dimword 64)with 18446744073709551616 in E;rewrite N.mod_small in E by lia;destruct Sep;lia.
Qed.
Lemma Yjrh {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size :
code s=Yi -> Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w -> Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) -> Ya s(strlit "stride") (n2w stride) -> Ya s(strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(Y5R,s)=(None,t) ->
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YXU=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YXU;cbn[eval extra.OPT_MMAP];rewrite(Ydn _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc & O).
intros a Low;apply O;left;rewrite Address;lia.
Qed.
Theorem Yh8c {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
forall a,Y1C tab order cap a ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbJe two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & Upper & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Outside;destruct(Yfdw tab nodes order cap idx pos a Ranges Ix Bound Outside)as(Out & Dist & CountDist).
transitivity(memory u a).
2:{ destruct Outside as[LowCell|HighCell].
- exact(Yjrh two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy a LowCell).
- apply Upper;destruct Ranges as(_ & Width & _);lia. }
exact(YcqY u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
End QkX.

Module QanN.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX Q2i.
Import QkX.
Theorem YfgO {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,Y1C tab order cap a ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros cell Apart.
pose proof(YZS pre tab keys nodes order pos size stride cap next LayoutP Ix)as Lp.
transitivity(memory pre cell);[exact(Yh8c pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Lp Tail cell Apart)|].
change(memory z cell=memory entry cell);apply Outside.
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;destruct Ranges as(HeaderRoom & NodeRoom & OrderRoom);change(w2n Yy)with 2952790016 in OrderRoom;lia).
destruct Ranges as(HeaderRoom & NodeRoom & OrderRoom);destruct Apart;lia.
Qed.
End QanN.

Module QpO.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Lemma YiMN {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> forall cell,Y1C tab order cap cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id & G & H & Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(YcM _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(YbE pre post _(Var Local(strlit "nl"))_ _(Ybc pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- exact(YfgO entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell Apart).
- intro Eq;apply(f_equal w2n)in Eq;destruct Layout as((HR & NR & OR) & _);change(w2n Yy)with 2952790016 in OR;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);destruct Apart;lia.
Qed.
Theorem Ya3V {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall cell,Y1C tab order cap cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab keys nodes order pos size stride cap)by
(change(YdP z tab keys nodes order pos size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(YiMN st0 fin tab idx size stride keys nodes order pos cap value ret(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End QpO.

Module QbIT.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import Qvx Q1D.
Import QHa.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import QBA Qc9.
Import QKv Qbji QkX QanN Q8E QZa Q1g QwH.
Lemma outside_header tab nodes order cap cell off:
YlR tab nodes order cap ->Y1C tab order cap cell ->off<88 ->cell<>(tab+n2w off)%w.
Proof.
intros(A & B & C)Sep Small E;apply(f_equal w2n)in E;change(w2n Yy)with 2952790016 in C.
rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);destruct Sep;lia.
Qed.
Lemma Ygxl tab nodes order cap cell i off:
YlR tab nodes order cap ->Y1C tab order cap cell ->w2n i<=cap ->
List.In off[0;8;16;24] ->cell<>YbJ nodes i(n2w off).
Proof.
intros R Sep I Off E;apply(proj1(Yfdw tab nodes order cap i i cell R I I Sep));exists off;auto.
Qed.
Lemma Yi60 {F}(s t:state 64 F)tab nodes order cap idx value ret cell:
YlR tab nodes order cap ->Y1C tab order cap cell ->w2n idx<=cap ->
eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof. intros R A I B L V E;apply(proj2(Ya09 _ _ _ _ _ _ B L V E));exact(Ygxl _ _ _ _ _ _ 8 R A I(or_intror(or_introl eq_refl))). Qed.
Lemma YkF6 {F}(s t:state 64 F)tab nodes order cap ni nl n p ret cell:
YlR tab nodes order cap ->Y1C tab order cap cell ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yus,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R A BI BL BN BP T Read I L N P Run.
destruct(YaOL _ _ _ _ _ _ _ _ _ T Read I L N P Run cell)as[Same|(w & _ & In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->cell<>YbJ nodes i(n2w off))by(intros;eapply Ygxl;eassumption).
pose proof(outside_header _ _ _ _ _ 56 R A ltac:(lia))as Header.
cbn[YOz List.In]in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem YjhT {F} (s t:state 64 F)tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->forall cell,Y1C tab order cap cell ->memory t cell=memory s cell.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yeal entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call)as(-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof New as((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes))by(exact(Ydn pre tab 40 nodes Tp(proj1 Ns)(proj2 Ns))).
intros cell Apart;transitivity(memory pre cell).
- eapply(YkF6 pre fin tab nodes order cap ni nl n p ret cell Range Apart BI BL BN BP Tp Read(YaS _ _ _));[apply Yav;[discriminate|exact L]|apply Yav;[discriminate|exact N]|apply Yav;[discriminate|exact P]|exact Tail].
- destruct Layout as((R & _ & _ & _ & _ & _ & _ & _ & Ns0 & _) & Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia]).
assert(H:YC0 entry tab ni(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(Ya08 entry z tab nodes ni(n2w cap)d _ Code eq_refl eq_refl H Bound Ns0 Call)as(_ & Writes).
change(memory z cell=memory entry cell);rewrite Writes,YUG by exact(proj1(Yfdw _ _ _ _ _ _ _ R BI BI Apart));destruct(decide _);[exfalso;exact(outside_header _ _ _ _ _ 64 R Apart ltac:(lia)ltac:(congruence))|reflexivity].
Qed.
End QbIT.

Module QcBU.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qbfy QKv QBA QbV5.
Import QbIT QanN QkX.
Theorem YfpQ {F} (s t:state 64 F)tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
forall cell,Y1C tab order cap cell ->memory t cell=memory s cell.
Proof.
intros(Lay & Head)Room Pos BN BP M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- exact(YjhT pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)BI ltac:(lia)BN BP(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Tail cell Apart).
- exact(YfgO entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia)Pos Lay Call cell Apart).
Qed.
End QcBU.

Module QcBV.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Qaas QHy Q8k QkU Q0N.
Import QBA Qaii.
Import QcBU QkX.
Theorem Yk4m {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
forall cell,Y1C tab order cap cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as(_ & KL & KR & _ & W & _);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Yawj s t Yka nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 nodes T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell Apart;change(memory(Yl t)cell=memory(Yl s)cell);rewrite <-Final,<-Fr.
exact(YfpQ u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(Yl u));rewrite Fr;exact M)Tu Du Vu I P Tail cell Apart).
Qed.
End QcBV.

Module Qpn.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import QcBV QkX QbIT.
Import Qdk.
Theorem Ylu0 {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->YyW s tab nodes order root size pos cap live tag stored ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->forall cell,Y1C tab order cap cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros cell Apart;change(memory(Yl t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(Yi60 pre fin tab nodes order cap leaf value ret cell Range Apart ltac:(pose proof(Before leaf Live);lia)).
+ apply(Ydn pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index & Part & Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YblM _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros cell Apart;change(memory(Yl t)cell=memory s cell);rewrite Frame.
exact(Yk4m pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New cell Apart).
Qed.
Theorem Ylvp {F} (s t:state 64 F)tab keys nodes order pos size stride cap next value key ret:
YxL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,Y1C tab order cap cell ->memory t cell=memory s cell.
Proof.
intros((Lay & Head) & root & live & tag & Routed & Before)Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in *.
pose proof Routed as((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros cell Apart;change(memory last cell=memory(Yl s)cell);rewrite <-F0.
apply(Ylu0 st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdP(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YaKv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact Apart.
Qed.
End Qpn.

Module Qhg.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import QbmF QKv QaJy Qid Qme Qc9 QhT.
Import Qb1H Qr4 Qb1I Qb8b.
Lemma Yca0 {F} (s:state 64 F)tab keys nodes order size stride cap:
1<=cap ->YcxW s tab keys nodes order(n2w 0)(n2w 1)size stride cap ->
YxL s tab keys nodes order size stride cap(n2w 1)(n2w 2).
Proof.
intros Cap Ready;pose proof Ready as(Lay & Head & _);split;[exact(conj Lay Head)|].
exists(n2w 1),(fun i=>i=n2w 1),(fun _=>n2w(size*8));split;[|intros i ->;change(0<1<2);lia].
split;[exact(Yg7w s tab keys nodes order size stride cap Cap Ready)|split;[apply Ye8h|apply Ye8i]].
Qed.
Section Calls.
Context {F:Type} (tab order:word 64)(size cap:N).
Inductive setter_calls:state 64 F ->state 64 F ->N ->N ->Prop:=
| setters_done s:setter_calls s s 0 0
| setters_step s entry t final value key heap ret work calls rest:
Yl entry=Yl s ->YHk tab order cap key size ->w2n key+size<=dimword 64 ->
Yo entry heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
Ya entry(strlit "t")tab ->FLOOKUP(locals entry)(strlit "value")=Some(Val value) ->Ya entry(strlit "key")key ->
evaluate(Yh guestFn_htab_set,entry)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_set)entry=Some work ->
setter_calls t final calls rest ->setter_calls s final(1+calls)(work+rest).


End Calls.
End Qhg.

Module QabU.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Import alignment.
Import Qik Qdl QbMO QwX QdK.
Lemma YbHW {F} k e q(s t:state 64 F)p bytes ret:
code s=Yi -> Yo s p -> w2n p<=w2n Yy -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)next,next=Yaa p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=Yi /\ Yo entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n Yy /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\globals final=globals t.
Proof.
intros C Hp Fit V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z bytes val C ltac:(reflexivity)Alloc)
as(base & Start & Room & Lim & -> & Mem & G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yaa p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Theorem YhAP {F} (s t:state 64 F)tab nodes cap ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "ncap") (n2w cap) ->
Yo s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n Yy -> (cap+1)*32<dimword 64 ->
evaluate(YdhI,s)=(Some(panSem.Return ret),t) ->
exists order stop,Yj t tab 40=panSem.Word nodes /\Yj t tab 48=panSem.Word order /\
Yo t stop /\aligned 3 order /\aligned 3 stop /\w2n order+(cap+1)*8<=w2n stop /\w2n stop<=w2n Yy.
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct(YbHW _ _ _ _ _ _ _ _ C Hp Fit(YcfR _ _ 32 Cap)E)
as(u & final & order & OrderExact & Lu & Mu & Cu & Ou & Room & Limit & Run & Out & Gout).
assert(Tu:Ya u(strlit "t")tab /\ Ya u(strlit "nodes")nodes /\ Ya u(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as(Tu & Nu & Capu).
destruct(YcM _ _ _ _ _ _ Run)as(v & Put & Tail).
destruct(YbE _ _ _(Var Local(strlit "nodes"))_ _(Ybc u _ _(n2w 40)Tu)Nu Put)as(_ & Node & Other).
destruct(Ybi _ _ _ _ Put)as[Lv Gv].
assert(Ov:Yo v order)by(unfold Yo;rewrite Gv;exact Ou).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cu).
assert(Kv:Ya v(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lv;exact Capu).
destruct(YbHW _ _ _ _ _ _ _ _ Cv Ov Limit(YcfR v cap 8 Kv)Tail)as(w & z & stop & StopExact & Lw & Mw & Cw & Hstop & OrdRoom & End & Init & Mfinal & Gfinal).
assert(W:Ya w(strlit "t")tab /\ Ya w(strlit "order")order /\ Ya w(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as(Tw & Ow & Kw).
destruct(Yah4 w w z _ _ _ YctU ret eq_refl(YeMY _ _ _ _ Tw Ow Kw)Init)as(-> & _ & Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order,stop.
assert(Read:forall off,off<dimword 64 -> Yj t tab off=offset_value(YdIY order(n2w cap))off(Yj v tab off)).
{ intros off Bound;unfold Yj;rewrite <-Out,<-Mfinal,Writes,YSp;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
split;[rewrite Read by reflexivity;exact Node|split;[rewrite Read by reflexivity;reflexivity|]].
assert(G:globals z=globals w)by(exact(globals_check_sound _ YzT YctU eq_refl w z _ Cw Init)).
split;[unfold Yo;rewrite <-Gout,<-Gfinal,G;exact Hstop|].
split;[rewrite OrderExact;apply aligned_align|split;[rewrite StopExact;apply aligned_align|lia]].
Qed.
End QabU.

Module Qlx.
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
Import QT QU Qak Qgn Qea Qbd QgP QmG QaF QaJ QY.
Open Scope N_scope.
Import QgV Qae Qat QaC QN Qa7 Qd0.
Local Opaque evaluate Yi.
Import Qad.
Import Qtc Qgk QaX.
Import QcfJ QbMO.
Definition table_stride(len:word 64):=word_and(len+(n2w 7+n2w 0))%w(n2w 0-n2w 8)%w.
Definition initial_node_array tab len(raw:word 64):=Yaa(Yaa tab(n2w 88))(n2w(N.max 2(w2n raw)+1)*table_stride len)%w.
Import alignment.
Import QabU Qtc.
Definition YSK {F}(s:state 64 F)tab cap:=exists keys nodes order stop,
Yj s tab 32=Word keys /\Yj s tab 40=Word nodes /\Yj s tab 48=Word order /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\Yo s stop /\aligned 3 stop /\w2n order+(cap+1)*8<=w2n stop.
Lemma Yhgt {F}(s t:state 64 F)tab cap:memory s=memory t ->globals s=globals t ->YSK s tab cap ->YSK t tab cap.
Proof. unfold YSK,Yj,Yo;intros <- <-;trivial. Qed.
Theorem Yf96 {F} (s t:state 64 F)tab keys len stride raw cap ret:
aligned 3 keys ->code s=Yi -> Yo s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n Yy ->
Ya s(strlit "t")tab -> Ya s(strlit "key_len")len -> Ya s(strlit "stride")stride ->
Ya s(strlit "cap")raw -> Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(YdAw,s)=(Some(panSem.Return ret),t) -> YSK t tab cap.
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert(Values:header_values s YbnO(YbCF len stride raw)).
{ unfold YbnO,YbCF;cbn[header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption || reflexivity. }
destruct(YdyV s tab _ _ _ Values s t ret eq_refl T Run)as(u & Lu & Gu & Cu & Init & KeyRun).
assert(bytes:eval u Ybtw=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[Ybtw eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yo u keys)by(unfold Yo;rewrite Gu;exact Hp).
destruct(YbHW _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)
as(v & last & nodes & Exact & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End & GE).
assert(Tv:Ya v(strlit "t")tab /\ Ya v(strlit "keys")keys /\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv & Key & Kv);destruct(YcM _ _ _ _ _ _ Stores)as(z & Put & Tail).
destruct(YbE _ _ _(Var Local(strlit "keys"))_ _(Ybc v _ _(n2w 32)Tv)Key Put)as(_ & KeySlot & Old).
destruct(Ybi _ _ _ _ Put)as(Lz & Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yo z nodes)by(unfold Yo;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)as Cz.
destruct(Yeaa z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia)NodeFit Small Tail)as(ord & _ & _ & _ & _ & _ & _ & _ & _ & Lower).
destruct(YhAP z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia)NodeFit Small Tail)as(order & stop & No & Or & H & AO & AS & Space & Lim).
apply(Yhgt last t tab cap End GE);exists keys,nodes,order,stop;split;[rewrite Lower by lia;exact KeySlot|].
split;[exact No|split;[exact Or|split;[exact AK|split;[rewrite Exact;apply aligned_align|auto 8]]]].
Qed.
Theorem YfGB {F} (s t:state 64 F)tab len raw ret :
code s=Yi -> Yo s tab -> w2n tab<=w2n Yy ->
Ya s(strlit "key_len")len -> Ya s(strlit "cap")raw ->
(N.max 2(w2n raw)+1)*32<dimword 64 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
YSK t tab(N.max 2(w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YbHW _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)
as(entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End & GE).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & V & T & ->).
assert(Le:Ya entry(strlit "key_len")len)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn[eval extra.OPT_MMAP]in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v)in V;injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ T)as(v & z & Vc & Guard & ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:YSK z tab(N.max 2(w2n raw))).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(Yf96 _ _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(Yf96 before _ tab keys len(table_stride len)raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
exact(Yhgt _ _ _ _ End GE Result).
Qed.
End Qlx.

Module Qlm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import Parameters.
Import QaS QdK QbP Qhp Qlx Qc9 Qad QaF Qak QN QT QQ Qaw QKv.
Open Scope N_scope.
Definition Ybz0:=fold_left Yp4(map strlit["trap_with";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set"])YK9.
Lemma Yd1o {F} low:@YtB(YaG low)F Ybz0.
Proof. exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)_ _(YazF low)). Qed.
Definition YdiC {F}(s:state 64 F)(keys nodes order:word 64)cap:=
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\YaG(w2n order+(cap+1)*8)(globals s).


Lemma YabM {F}(s t:state 64 F)p r low:
arena_check Ybz0 p=true ->mapped s ->YaG low(globals s) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->YaG low(globals t).
Proof.
intros Check M Floor Run[->|(v & ->)];eapply(Yp8 _(Ytr low)_(Yd1o low)p Check s t _ M Floor Run);exact Logic.I.
Qed.
End Qlm.

Module Qse.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qlm Qlx.
Definition warm_sender:=Call(Some(None,None))(strlit "htab_set")[loc "aa";loc "sender";Const(n2w 1)].
Definition Yhas:=match Yatp with Seq _(DecCall _ _ _ _(Seq _(Seq _ cont)))=>cont|_=>panLang.Skip end.
Definition YbCS:=match Yatp with Seq _ c=>c|_=>panLang.Skip end.












Local Opaque Yi guestAst evaluate.


Definition Ygah(p:prog 64):=match p with
|Seq panLang.Skip(Seq(Assign Local _ _) (Seq(While(Cmp Less _(Const w)) (Seq(Call _ f _)_))_))=>bool_decide(w=n2w 18)&&bool_decide(f=strlit "htab_set")
|_=>false end.
Definition sender_path:=[seq_second;binding_tail;seq_second;seq_second].
End Qse.

Module Qq3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Definition YQS:=strlit "precompile_addrs".
Definition setter_family:=Ydv(List.map strlit["htab_set";"htab_find_leaf";"htab_first_diff";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"memcpy";"memeq";"alloc";"trap_with"]).
Example protected_precompiles:forallb(entry_ok YQS setter_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YhnL(e:exp 64):=Call(Some(None,None))(strlit "htab_set")[loc "aa";e;Const(n2w 1)].
Import Qlm.
End Qq3.

Module Qdf.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaV Qbr QCx.
Open Scope N_scope.
Local Opaque evaluate.
Import Qbv Qh2 Qf2.
Fixpoint ordinary_with_bytes(p:prog 64):bool:=match p with
|StoreByte _ _=>true
|While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ordinary_with_bytes q
|Seq x y|If _ x y=>ordinary_with_bytes x &&ordinary_with_bytes y
|_=>ordinary_or_raise p end.
Lemma YfQ {F} p:ordinary_with_bytes p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->Yaw8 r.
Proof.
induction p;cbn[ordinary_with_bytes];intros H st t r E;try solve[exact(Ywh _ H _ _ _ E)].
all:try solve[eapply(Ybvo _ _(IHp H));exact E].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- _;exact Logic.I].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
- destruct(eval st e)as[[[w]| | ]|],(eval st e0)as[[[v]| | ]|];try solve[injection E as <- _;exact Logic.I].
destruct(mem_store_byte _ _ _ _ _);injection E as <- _;exact Logic.I.
- apply andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as <- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- _;exact Logic.I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact Logic.I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;exact Logic.I].
destruct(clock st=?0);[injection E as <- _;exact Logic.I|];rewrite fix_clock_evaluate in E;destruct(evaluate(pc,_))as[[o|]u];[destruct o|];try solve[injection E as <- _;exact Logic.I].
destruct(_ && _)%bool;[|injection E as <- _;exact Logic.I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
Qed.
Theorem Yb6S {F} root(start:state 64 F)(P:state 64 F->Prop)g p:
(forall s t,Yx t=Yx s ->P s ->P t) ->ordinary_with_bytes p=true ->
YdX root start P p ->YdX root start P(While g p).
Proof.
intros Same Safe Body s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> r t At Credit E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _)eqn:On;[|injection E as <- <-;exact Credit].
destruct(clock s=?0)eqn:Tick;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start p(dec_clock s))by(exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))).
assert(Fund:P(dec_clock s))by exact(Same s(dec_clock s)eq_refl Credit).
destruct(evaluate(p,dec_clock s))as[[v|]u]eqn:B.
- pose proof(YfQ p Safe _ _ _ B)as Ord;destruct v;try contradiction;
injection E as <- <-;exact(Body _ _ _ Visit Fund B Flow).
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in *;lia).
apply(IH(clock u)L u eq_refl r t(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl))) (Body _ _ _ Visit Fund B Logic.I)E Flow).
Qed.
End Qdf.

Module QvB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Definition YLQ:=strlit "i".
Definition Yb6K:=Op asm.Add[Var Global YQS;Panop Mul[Var Local YLQ;Const(n2w 20)]]:exp 64.
Definition YeeX:=Assign Local YLQ(increment YLQ(n2w 1)):prog 64.
Definition YlJW:=Seq(YhnL Yb6K)YeeX.
Definition YcFf:=Cmp Less(Var Local YLQ)(Const(n2w 18)):exp 64.
Definition warm_loop:=While YcFf YlJW.
Definition Yd9A:=match Yhas with Seq _(Seq _(Seq _ tail))=>tail|_=>panLang.Skip end.
End QvB.

Module QzE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Definition YhtA:=match Yd9A with Seq _(Seq(While g _)_)=>g|_=>Const(n2w 0)end.
Definition Yflw:=match Yd9A with Seq _(Seq(While _ body)_)=>body|_=>panLang.Skip end.
Definition access_key:=match Yflw with Seq(Call _ _[_;e;_])_=>e|_=>Const(n2w 0)end.
Definition access_loop:=While YhtA Yflw.
Definition YhyW:=match Yd9A with Seq _(Seq _ tail)=>tail|_=>panLang.Skip end.


Import Qlm.
Definition YhtX {F}(s:state 64 F)tab cap keys nodes order pos next:=
YxL s tab keys nodes order 20 24 cap pos next /\YdiC s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
Definition access_layout {F}(s:state 64 F)tab:=exists cap keys nodes order pos next,
YhtX s tab cap keys nodes order pos next.


Local Opaque Yi guestAst evaluate.
End QzE.

Module Q5a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.



Definition YaFU {F}(s:state 64 F)(tab array:word 64) (count:N):=
forall j,j<count ->let slot:=Ygh array(n2w j)8 in
w2n slot+8<=w2n tab /\exists key,memory s slot=panSem.Word key /\w2n key+27<=w2n tab.
End Q5a.

Module QpR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
Import QoM Qbi QhZ Qq3 Qse.
Fixpoint init_spine(mark:prog 64->bool)(allow:funname->bool)(n:nat)(p:prog 64):bool:=
match n with O=>true|S k=>match p with Seq a b=>negb(mark p) &&excludes_site mark allow a &&init_spine mark allow k b|_=>false end end.
Lemma YahO {F} mark allow n p(s:state 64 F)q t:
forallb(YaE mark allow)(functions guestAst)=true ->code s=Yi ->
init_spine mark allow n p=true ->mark q=true ->reached p s q t ->
exists u,evaluate(fst(split_sequence n p),s)=(None,u) /\reached(snd(split_sequence n p))u q t.
Proof.
intros Closed;revert p s;induction n as[|n IH];intros p s C Checked Mark Visit.
- exists s;split;[rewrite evaluate_eqn;reflexivity|exact Visit].
- destruct p;cbn[init_spine]in Checked;try discriminate Checked.
apply andb_true_iff in Checked as(Pair & Next);apply andb_true_iff in Pair as(Off & Left).
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(r & v & Edge & More)];[rewrite Mark in Off;discriminate|].
inversion Edge;subst.
+ pose proof(YaT _ _ Closed _ _ _ _ C Left More);congruence.
+ lazymatch goal with E:evaluate(p1,s)=(None,?mid) |- _=>pose proof E as First;destruct(IH _ mid(eq_trans(evaluate_code_invariant _ _ _ _ E)C)Next Mark More)as(u & Bind & Path)end.
cbn[split_sequence];lazymatch type of Bind with evaluate(fst(split_sequence _ ?tail),_)=_=>destruct(split_sequence n tail)as[a b]eqn:Parts in * end;cbn[fst snd]in *;exists u;split;[|exact Path].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,First;exact Bind.
Qed.
Definition YN5:=Ydv YbQK.
Definition YBU:=snd(split_sequence 14 YoD).
Definition YC7(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "fork_init")).
Example fork_site_checked:
forallb(YaE Ygah YN5)(functions guestAst)=true /\init_spine Ygah YN5 14 YoD=true /\
forallb(entry_ok YQS YC7)(functions guestAst)=true /\keeps_key YQS YC7 YBU=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qau.
End QpR.

Module Qa3O.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QbY QaS Qhp ProtectedGlobal QdK QxJ.
Definition Yzv:=Yh guestFn_fork_init.
Definition Ydv6:=fst(split_sequence 2 Yzv).
Definition YcHN:=Call(Some(Some(Global,YQS),None))(strlit "alloc")[Panop Mul[Const(n2w 18);Const(n2w 20)]]:prog 64.
Definition YbZn:=snd(split_sequence 3 Yzv).
Definition Ydv5:=fold_left Yp4(map strlit["bswap64";"st_be32";"st_be64";"addr_from_words"])Yeth.
Lemma Yeuh {F} low:@YtB(YaG low)F Ydv5.
Proof. exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)_ _(YaHI low)). Qed.
Example fork_effects:arena_check Ydv5 Ydv6=true /\arena_check Ydv5 YbZn=true /\keeps_key YQS YC7 YbZn=true /\falls_through Ydv6=true /\snd(split_sequence 2 Yzv)=Seq YcHN YbZn.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YeSl {F}(s:state 64 F):=exists base,FLOOKUP(globals s)YQS=Some(ValWord base) /\YaG(w2n base+360)(globals s).
Theorem YiOV {F}(s t:state 64 F)ret:mapped s ->YaG 0(globals s) ->
evaluate(Yzv,s)=(Some(panSem.Return ret),t) ->YeSl t.
Proof.
intros M Floor Run;rewrite(Ydah 2 Yzv s)in Run;change(evaluate(Seq Ydv6(snd(split_sequence 2 Yzv)),s)=(Some(panSem.Return ret),t))in Run.
destruct fork_effects as(P & Suf & Safe & Flow & Shape);rewrite Shape in Run.
destruct(YaB _ _ _ _ _ Flow Run)as(u & Before & Rest).
destruct(YaB YcHN YbZn u t ret eq_refl Rest)as(v & Alloc & Tail).
destruct(Yp8 _(Ytr 0)_(Yeuh 0)_ P s u None M Floor Before Logic.I)as(base & Hp & _ & Limit).
assert(Mu:mapped u)by exact(YP _ _ _ _ Before M).
assert(A:evaluate(Yk2 YQS 360,u)=(None,v)).
{ rewrite evaluate_eqn in Alloc|-*;exact Alloc. }
destruct(Yr6 u v YQS 360 base(proj1 Mu)Hp Limit ltac:(reflexivity)A)as(Room & End & _ & G).
assert(Ptr:FLOOKUP(globals v)YQS=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(FloorV:YaG(w2n base+360)(globals v)).
{ exists(Yaa base(n2w 360));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|auto]. }
assert(Mv:mapped v)by exact(YP _ _ _ _ Alloc Mu).
exists base;split;[rewrite(Yao _ _(proj1(proj2(proj2 fork_site_checked)))(YbZn,v) (proj1 Mv)Safe _ _ Tail);exact Ptr|].
exact(Yp8 _(Ytr _)_(Yeuh _)_ Suf v t _ Mv FloorV Tail Logic.I).
Qed.
End Qa3O.

Module QbqH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QbY QaS Qhp ProtectedGlobal QdK QxJ.
Import Qa3O Qjv Qs0 Qwm.
Definition YecC:=fst(split_sequence 12 Ycnf).
Definition Y3m:prog 64:=Call(Some(None,None))(strlit "fork_init")[].
Example fork_call_position:snd(split_sequence 12 Ycnf)=Seq Y3m panLang.Skip /\arena_check Yye YecC=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem YljF {F}(s t:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(Yfal,s)=(None,t) ->YeSl t.
Proof.
intros M Base Run;change(evaluate(Seq Yf2 Ycnf,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(Yf2,s))as[[stop|]u]eqn:First in Run;[discriminate|].
pose proof(Yyi s u M Base First)as Init;pose proof(YP _ _ _ _ First M)as Mu.
rewrite(Ydah 12 Ycnf u)in Run;change(evaluate(Seq YecC(Seq Y3m panLang.Skip),u)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(YecC,u))as[[stop|]v]eqn:Initializers in Run;[discriminate|].
destruct(YvL Yye YHz _(proj2 fork_call_position)u v None Mu Init Initializers Logic.I)as(hp & fp & sp & Ptr & Ord).
pose proof(YP _ _ _ _ Initializers Mu)as Mv.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(Y3m,v))as[[stop|]z]eqn:Fork in Run;[discriminate|].
rewrite evaluate_eqn in Run;injection Run as <-.
destruct(YbI _ _ _ _ _ Fork Logic.I)as(vs & p & ls & rt & ret & mid & A & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([], (Yzv,One)))by(vm_compute;reflexivity).
pose proof(Yai v _ _ _ _ _ _ _ _(proj1 Mv)Fn L)as ->.
change(YeSl mid);apply(YiOV(set_locals ls(dec_clock v))mid ret Mv);[|exact Body].
exists hp;split;[exact(proj1 Ptr)|change(0<=w2n hp<=scratchStart);unfold YbK in Ord;lia].
Qed.
End QbqH.

Module Qdg.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Qcu Qpw Qao QiB QaN.
Section Property.
Variable property:option(panSem.v 64)->Prop.
Definition YjF {F}(s:state 64 F):=property(FLOOKUP(globals s)(strlit "heap_ptr")).
Definition YaX6 {F} lower(p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
Y5D r ->lower<=clock t ->YjF s ->YjF t.
Definition YeRR {F} lower p(s:state 64 F):=forall q u,child_run p s q u ->YaX6 lower q u.
Lemma Yg0o {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
YjF s ->YjF t.
Proof. unfold YjF;intros ->;trivial. Qed.
Lemma YkaS {F} kind k v(s:state 64 F):Yavd(strlit "heap_ptr")(Some(kind,k))=true ->
YjF s ->YjF(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn[Yavd];intro Ne;apply bool_decide_spec in Ne.
apply Yg0o;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate Yi YjF.
Theorem YkaQ {F} lower kind f args(s:state 64 F):
YhO(Call kind f args)=true ->YeRR lower(Call kind f args)s ->
YaX6 lower(Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(called_run kind _ _ _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|].
destruct kind as[[[[k key]|]h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
apply YkaS;[unfold YhO in Q;change((true && (Yavd(strlit "heap_ptr")(Some(k,key)) && match h with Some(_,(_,b0))=>YhO b0|None=>true end))%bool=true)in Q;apply andb_true_iff in Q as[_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as[[dst[[label[binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as[T V];apply bool_decide_spec in T.
refine(Children _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V)_ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock u)in Bound;lia.
Qed.
Theorem YkaP {F} lower key shape f args q(s:state 64 F):
YeRR lower(DecCall key shape f args q)s ->YaX6 lower(DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Body.
pose proof(Children _ _(bound_run key shape _ _ q _ _ _ _ Entry)o u Body)as Child.
destruct o as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[res z]eqn:Tail;injection E as <- <-.
refine(Children _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T)_ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail)as Bound;change(clock z<=clock u)in Bound.
change(lower<=clock z)in Lower;lia.
Qed.
Local Opaque Yi evaluate.
Lemma Yizw {F} lower p(s:state 64 F):
code s=Yi ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->YaX6 lower p s.
Proof. intros C Q r t E _ _;apply Yg0o;exact(Yao _ _(Ycta _) (p,s)C Q _ _ E). Qed.
Theorem YkaV {F} lower p(s:state 64 F):
code s=Yi ->YhO p=true ->YeRR lower p s ->YaX6 lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply Yizw;[exact C|exact Q]|apply YkaQ;assumption|apply YkaP;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[val|]eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
exact(Children _ _(dec_run _ _ _ _ _ _ V Sh)_ _ B Ok Low Range).
- destruct(evaluate(p1,s))as[[x|]u]eqn:B.
+ injection E as <- <-;exact(Children _ _(seq_left_run p1 p2 s)_ _ B Ok Low Range).
+ refine(Children _ _(seq_right_run _ _ _ _ B)_ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _(seq_left_run p1 p2 s)_ _ B I ltac:(lia)Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G)as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s))as[exit u]eqn:B;pose proof(Children _ _(while_body_run _ _ _ _ G Nz K)exit u B)as Body.
destruct exit as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _(while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto))_ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.

End Property.
End Qdg.

Module Qct.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Definition heap_observer(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release") ||
(bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) ||
(bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq"))
|Call _ f _=>bool_decide(f=strlit "heap_release")
|_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::Yac3).
Example observer_table:forallb(YaE heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f Yac3 ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate Yi.
Import Qdg.
Section ReachProperty.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N)(property:option(panSem.v 64)->Prop).
Hypothesis Code:code start=Yi.
Hypothesis ApplyWriter:forall p s q u,reached root start p s ->Ycl7 p s q u ->YaX6 property lower q u.
Theorem YaX7 x:reached root start(fst x)(snd x) ->YhO(fst x)=true ->YaX6 property lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal;pose proof(YN _ _ Code _ _ Site)as CurrentCode;apply(YkaV property lower p s CurrentCode Normal).
intros q u Edge;destruct(Yb0u p s q u Edge CurrentCode Normal)as[Safe|W].
- exact(IH(q,u)(YLd _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(ApplyWriter _ _ _ _ Site W).
Qed.
Let Valid p(s:state 64 F):=YhO p=true /\(lower<=clock s ->YjF property s).
Variable observer:prog 64->bool.
Hypothesis Table:forallb(YaE observer writer_family)(functions guestAst)=true.
Let Closed p:=excludes_site observer writer_family p=true.
Lemma YdMt p s q u:reached root start p s ->YhO p=true ->child_run p s q u ->
YaX6 property lower q u.
Proof.
intros Site Pure Edge;destruct(Yb0u p s q u Edge(YN _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(YaX7(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(ApplyWriter p s q u Site Writer).
Qed.
Lemma YkaR p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->YjF property u).
Proof.
intros Site(Safe & Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YA8 _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YdMt _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YdMt _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YdMt _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YdMt _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YadY:YjF property start ->YhO root=true ->
forall p s,reached root start p s ->observer p=true ->lower<=clock s ->YjF property s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+ destruct(Yb0u _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(YkaR _ _ _ _ Path(conj Safe Range)H)].
* right;destruct Writer as(f & args & ls & sh & W & _ & Enter & _).
exact(Yeh observer writer_family Table _ _ _ _ _ _ C Enter(writer_allowed f W)).
+ right;exact(YDk observer writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaT observer writer_family Table p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End ReachProperty.
End Qct.

Module QcI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qaw.
Open Scope N_scope.

Import Qdw Qae QqB QbL Qk0 QkR QbO QJ.
Local Opaque evaluate Yi.
Import QcA Qdg Qn3 Qcu QaS.
Definition Ykk low(value:option(panSem.v 64)):=exists hp,value=Some(ValWord hp) /\low<=w2n hp<=w2n Yy.
Lemma YkFK {F} low(s t:state 64 F)w v:Ya s(strlit "m")w ->
low<=w2n w<=w2n Yy ->evaluate(Yh guestFn_heap_release,s)=(Some(panSem.Return v),t) ->YjF(Ykk low)t.
Proof.
intros W B R;unfold Yh in R;cbn[guestFn_heap_release body]in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body eval lookup_kvar]in R;unfold Ya in W;rewrite W in R.
destruct(is_valid_value _ _ _ _)in R;[|discriminate R];rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R.
destruct(_<=?_)in R;[injection R as _ <-|discriminate R].
exists w;split;[cbn[globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma YiEA {F} low(s t:state 64 F)f ps p rt tag v:
List.In f Yac3 ->FLOOKUP Yi f=Some(ps,(p,rt)) ->code s=Yi ->YjF(Ykk low)s ->
evaluate(p,s)=(Some(Exception tag v),t) ->YjF(Ykk low)t.
Proof.
intros In Decl C(hp & Ptr & Range)E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f Yace)by(cbv[Yac3 Yace List.map List.In]in *;tauto).
apply forallb_forall with(x:=f)in T;[|exact Member];unfold YbGq in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr")in T;[|left;reflexivity].
exists hp;split;[rewrite(YbUq _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Lemma YlSN {F} low lower f args b ls sh(s:state 64 F):
List.In f Yac3 ->f<>strlit "mem_init" ->lookup_code Yi f args=Some(b,(ls,sh)) ->code s=Yi ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->low<=w2n w<=w2n Yy) ->
YaX6(Ykk low)lower b(set_locals ls s).
Proof.
intros In Init Lookup C Marks r t E Ok Threshold Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(YbSV body false(YfkC f ps body rt In D)_ _ _ E)as Exits.
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- cbn[Yac3 List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];[contradiction| |].
+ assert(A:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ A Lookup)as(n & _ & Arg & ->).
destruct(YdK(set_locals ls s)t n v C Arg E)as(hp & P & Room & Fit & _ & _ & G).
destruct Range as(w & Ptr & Below & Upper);rewrite P in Ptr;injection Ptr as ->.
exists(Yaa w n);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
+ destruct(YdY _ _ _ _ _ _ _ _ YbfC Lookup)as(w & _ & W & ->).
refine(YkFK low(set_locals ls s)t w v W(Marks _ eq_refl w W)E).
pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock s)in Bound;lia.
- exact(YiEA low(set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End QcI.

Module Qlb.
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
Import Qs8.
Import QaP.
Import Qdw QbO QkR QG.
Import Qk0 QcA Qbw.
Import QaN QcI Qdg Qct Qn3 Qao QiB Qax Qaw.
Import Parameters.
Import Qcu QbL Qae.
Section Floor.
Context {F:Type} (root:prog 64) (start:state 64 F) (low:N).
Definition Yao0 lower:=forall p s args b ls sh w,
reached root start p s ->YcoK p args ->lower<=clock s ->
QJ.entry_call s(strlit "heap_release")args b ls sh ->
Ya(set_locals ls(dec_clock s))(strlit "m")w ->low<=w2n w<=w2n Yy.
Definition Yfz9 lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[]tail)s ->lower<=clock s ->YjF(Ykk low)s.
Lemma YkY3 lower:code start=Yi ->YjK[]root=true ->
Yfz9(lower+1) ->Yao0 lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:Ybck root start(clock s)(ValWord w)).
{ destruct p;cbn[YcoK]in Release;try contradiction;destruct Release as[-> ->].
- eapply YeWf;eassumption.
- eapply YeVU;eassumption. }
destruct Old as(st & k & mark_shape & tail & Earlier & Before & Ptr).
destruct(Capt _ _ _ _ Earlier ltac:(lia))as(hp & P & Bounds).
rewrite P in Ptr;injection Ptr as ->;exact Bounds.
Qed.
Theorem YaMc:
code start=Yi ->YjK[]root=true ->
(forall lower,Yao0 lower ->Yfz9 lower) ->
Yao0 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->Yao0 lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(YaH _ _ _ _ Site);lia.
- apply(YkY3 lower C Check);apply Propagate.
apply(IH(fuel-1)ltac:(lia) (lower+1));lia. }
apply(R(clock start+1)0);lia.
Qed.
Hypothesis Code:code start=Yi.
Hypothesis NoInit:forall p s args,reached root start p s ->YJ p(strlit "mem_init")args ->False.
Lemma Y1P lower(Saved:Yao0 lower)p s q u:
reached root start p s ->Ycl7 p s q u ->YaX6(Ykk low)lower q u.
Proof.
intros Site(f & args & ls & sh & In & Here & (vs & Args & L & Clock) & ->).
pose proof(YN _ _ Code _ _ Site)as C;pose proof L as Lookup;rewrite C in Lookup.
refine(YlSN low lower f vs q ls sh(dec_clock s)In _ Lookup C _).
- intros ->;exact(NoInit p s args Site Here).
- intros Low -> w M;refine(Saved p s args q ls sh w Site _ _ _ M).
+ destruct p;exact Here.
+ change(lower<=clock s-1)in Low;lia.
+ exists vs;auto.
Qed.
Theorem Ym0 observer:
forallb(YaE observer writer_family)(functions guestAst)=true ->
YjK[]root=true ->YhO root=true ->YjF(Ykk low)start ->
forall p s,reached root start p s ->observer p=true ->YjF(Ykk low)s.
Proof.
intros Table Marks Pure Init.
assert(Saved:Yao0 0).
{ apply(YaMc Code Marks);intros lower Old k sh tail s Site Bound.
exact(YadY root start lower(Ykk low)Code(Y1P lower Old)
heap_observer observer_table Init Pure _ _ Site ltac:(reflexivity)Bound). }
intros p s Site Mark;exact(YadY root start 0(Ykk low)Code
(Y1P 0 Saved)observer Table Init Pure p s Site Mark(N.le_0_l _)).
Qed.
End Floor.
End Qlb.

Module QfC.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qao Qax QaN QbO QkR Qk0 Qcu Qpw Qct Qlb Qdg QcI QcA Qdy QpR QkY Qse Qah.
Import string.
Open Scope N_scope.
Definition output_body:=match YBU with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition address_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition YlV:=invokes_name(strlit "mem_init").
Example output_floor_checks:
YBU=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body /\
forallb(YaE YlV YC7)(functions guestAst)=true /\
excludes_site YlV YC7 output_body=true /\
YjK[]output_body=true /\YhO output_body=true /\
forallb(YaE address_mark writer_family)(functions guestAst)=true /\
forallb(YaE address_mark YN5)(functions guestAst)=true /\
init_spine address_mark YN5 14 QoM.YoD=true /\
address_mark YbCS=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhxH {F} low(u s:state 64 F):
code u=Yi ->YjF(Ykk low)u ->
reached output_body u YbCS s ->YjF(Ykk low)s.
Proof.
destruct output_floor_checks as(_ & Closed & Ex & Marks & Pure & Table & _ & _ & Site).
intros C Init Path;refine(Ym0 output_body u low C _ address_mark Table Marks Pure Init _ _ Path Site).
intros p st args At Here;pose proof(YaT _ _ Closed _ _ _ _ C Ex At)as Absent.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
End QfC.

Module QcBW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QbY QaS Qhp ProtectedGlobal QdK.
Import Qa3O Qjv Qs0 Qwm.
Import QbqH QfC Qlb QcI Qdg Qct QiB QcA Qax Qau.
Import QbL QxJ Qab Qbi.
Local Opaque YBU output_body YbCS.
Lemma YjXO {F}(s t:state 64 F)body ls rt ret low:
code s=Yi ->YaG low(globals s) ->
QJ.entry_call s(strlit "alloc")[Const(n2w 256)]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
YaG(low+256)(globals t).
Proof.
intros C(hp & P & L & H) (vs & Args & Lookup & _)E;cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite C in Lookup;destruct(YdY _ _ _ _ _ _ _ _ Yet Lookup)as(n & Ns & Word & ->).
injection Ns as Eq;subst n.
destruct(YdK(set_locals ls(dec_clock s))t _ ret C Word E)as(p & B & Room & Fit & _ & _ & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in B;rewrite P in B;injection B as <-.
specialize(Room H);change(w2n hp+256<=w2n(Yaa hp(n2w 256)))in Room.
eexists;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
Qed.
Lemma Ykcc {F}(s t:state 64 F)low:
code s=Yi ->YaG low(globals s) ->reached YBU s YbCS t ->
YaG(low+256)(globals t).
Proof.
intros C Floor Path;destruct output_floor_checks as(Shape & _ & _ & _ & _ & Table & _ & _ & Mark).
rewrite Shape in Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & u & Edge & More)].
- assert(Off:address_mark(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body)=false)by reflexivity;congruence.
- inversion Edge;subst.
+ lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh address_mark writer_family Table _ _ _ _ _ _ C E ltac:(reflexivity))as Ex end.
pose proof(YaT _ _ Table q(set_locals ls(dec_clock s))_ _ C Ex More);congruence.
+ lazymatch goal with B:evaluate(_,_)=(Some(panSem.Return _),?z),E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(YjXO s z _ _ _ _ low C Floor E B)as Grow;
lazymatch type of More with reached _ ?st _ _=>refine(YhxH(low+256)st t(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Grow More)end end.
Qed.
Theorem YjA7 {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached YoD s YbCS t ->
exists base,FLOOKUP(globals t)YQS=Some(ValWord base) /\YaG(w2n base+360+256)(globals t).
Proof.
intros M Base Visit;destruct output_floor_checks as(_ & _ & _ & _ & _ & _ & Table & Spine & Mark).
destruct(YahO _ _ 14 YoD s YbCS t Table(proj1 M)Spine Mark Visit)as(u & E & Path).
destruct(YljF s u M Base E)as(base & Ptr & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)(proj1 M))as C.
destruct fork_site_checked as(_ & _ & Safe & Post);exists base;split.
- rewrite(proj2(Yam _ _ Safe _ _ _ _ C Post Path));exact Ptr.
- exact(Ykcc u t _ C Floor Path).
Qed.
Theorem YlfT {F}(start t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YbCS t ->
exists base,FLOOKUP(globals t)YQS=Some(ValWord base) /\YaG(w2n base+360+256)(globals t).
Proof.
intros M Base Path;pose proof(proj1 M)as C;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(b & main & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
exact(YjA7(set_locals ls(dec_clock start))t M Base More).
Qed.
End QcBW.

Module QiE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import QoM QcE Qq3 QpR QbY QaS Qhp ProtectedGlobal QdK.
Import Qa3O Qjv Qs0 Qwm.
Import QbqH QfC Qlb QcI Qdg Qct QiB QcA Qax Qau.
Import QbL QxJ Qab.
Import QcBW QJ0.
Local Opaque Yi guestAst evaluate.
Import QvB QzE Qa3O Qlb Qdg Qct QbO Qk0 Qcu Qpw QaN QkR QhZ QaS.
Definition Yd8R:=Seq panLang.Skip(Seq warm_sender Yhas).
Definition YfnR(p:prog 64):=match p with
|Call _ f[Var Local k;panLang.Load _ _;Const _]=>bool_decide(f=strlit "htab_set")&&bool_decide(k=strlit "aa")
|_=>false end.
Import Qlm.
Definition Yhgc:=match Yh guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example table_floor_checks:arena_check Ybz0 Yhgc=true /\
Yh guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]Yhgc /\
YjK[]Yd8R=true /\YhO Yd8R=true /\
excludes_site YlV YC7 Yd8R=true /\
forallb(YaE YfnR writer_family)(functions guestAst)=true /\YfnR(YhnL access_key)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.






Lemma YhxM {F}(s t:state 64 F)tab ret:mapped s ->Yo s tab ->w2n tab<=w2n Yy ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->YaG(w2n tab+88)(globals t).
Proof.
intros M Hp Lim Run;destruct table_floor_checks as(Checked & Shape & _);rewrite Shape in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & Lookup & Body & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 M)in Lookup;destruct(YdY _ _ _ _ _ _ _ _ Yet Lookup)as(n & Ns & Word & ->);injection Ns as Eq;subst n.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YdK en z(n2w 88)val(proj1 M)Word Body)as(p & Ptr & Room & Fit & _ & _ & Gl).
change(Yo s p)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Room Lim);change(w2n tab+88<=w2n(Yaa tab(n2w 88)))in Room.
assert(Floor:YaG(w2n tab+88)(globals z)).
{ exists(Yaa tab(n2w 88));split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|lia]. }
lazymatch type of Tail with evaluate(_,?st)=_=>exact(Yp8 _(Ytr _)_(Yd1o _)_ Checked st fin _(YP _ _ _ _ Body M)Floor Tail Logic.I)end.
Qed.
End QiE.

Module Q4g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Definition Y5T := Op asm.Add[Var Local(strlit "al_addrs");
Panop Mul[increment YLQ(n2w 1);panLang.Const(n2w 8)]] : exp 64.
Definition Yadv := panLang.Store Y5T(panLang.Load One(increment(strlit "acc")(n2w 0))).
Definition YbeM : prog 64 := panLang.Store(Var Local(strlit "al_addrs")) (panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])).
Import Qam QcN Qhj.
Definition YWa:prog 64:=match find_binding(strlit "al_addrs")Yar with
|Some(DecCall _ _ _ _(Seq _(Dec _ _ _(Dec _ _ _(Seq loop _)))))=>loop
|_=>panLang.Skip end.


Lemma Ybbu array j:w2n array+j*8<dimword 64 ->
w2n(Ygh array(n2w j)8)=w2n array+j*8.
Proof. intro Small;unfold Ygh;rewrite word_mul_n2w;apply Yq;exact Small. Qed.
Lemma YfWp {F}(s t:state 64 F)tab array j key:
YaFU s tab array j ->w2n array+(j+1)*8<=w2n tab ->w2n key+27<=w2n tab ->
memory t(Ygh array(n2w j)8)=panSem.Word key ->
(forall cell,cell<>Ygh array(n2w j)8 ->memory t cell=memory s cell) ->
YaFU t tab array(j+1).
Proof.
intros B End Low W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(Ybbu array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne].
- split;[lia|exists key;auto].
- destruct(B i ltac:(lia))as(R & k & V & K);split;[exact R|exists k;split;[|exact K]].
rewrite Keep;[exact V|intro Eq;pose proof(Ybbu array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.
Lemma copy_address_value {F}(s t:state 64 F)a e dst src w:
eval s a=Some(ValWord dst) ->eval s e=Some(ValWord src) ->memory s src=panSem.Word w ->
evaluate(panLang.Store a(panLang.Load One e),s)=(None,t) ->
memory t dst=panSem.Word w /\forall cell,cell<>dst ->memory t cell=memory s cell.
Proof.
intros A S Mem Run;pose proof Run as R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite A in R.
destruct(eval s(panLang.Load One e))as[v|]eqn:L in R;[|discriminate].
destruct(Yhm s e v L)as(k & ->);pose proof(Ym5 s e src k S L)as Cell;rewrite Mem in Cell;injection Cell as <-.
exact(proj2(YbE s t a _ dst w A L Run)).
Qed.
Lemma YfYJ {F}(s t:state 64 F)tab array be key:
Ya s(strlit "al_addrs")array ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n array+8<=w2n tab ->w2n key+27<=w2n tab ->
evaluate(YbeM,s)=(None,t) ->YaFU t tab array 1.
Proof.
intros A Be Cell Room Low Run.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity. }
destruct(copy_address_value s t(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Run)as(W & Frame).
assert(Z:Ygh array(n2w 0)8=array)by(unfold Ygh;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
apply(YfWp s t tab array 0 key);[intros j J;lia|lia|exact Low|rewrite Z;exact W|rewrite Z;exact Frame].
Qed.
Lemma YjuJ {F}(s t:state 64 F)tab array j record key:
Ya s(strlit "al_addrs")array ->Ya s YLQ(n2w j) ->Ya s(strlit "acc")record ->
memory s record=panSem.Word key ->w2n array+(j+2)*8<=w2n tab ->w2n key+27<=w2n tab ->
YaFU s tab array(j+1) ->evaluate(Yadv,s)=(None,t) ->
YaFU t tab array(j+2).
Proof.
intros A I Rec Cell Room Low Old Run.
assert(Dst:eval s Y5T=Some(ValWord(Ygh array(n2w(j+1))8))).
{ cbn[Y5T eval extra.OPT_MMAP];rewrite A,(Ybc s _ _ _ I).
unfold Ygh;rewrite word_add_n2w;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybc s _ _(n2w 0)Rec)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value s t _ _ _ record key Dst Src Cell Run)as(W & Keep).
replace(j+2)with((j+1)+1)by lia;apply(YfWp s t tab array(j+1)key Old ltac:(lia)Low W Keep).
Qed.
End Q4g.

Module Qwl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Local Opaque evaluate Yi.
Theorem Ya6y {F}(s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,Yo s m /\ret=ValWord m /\
(w2n m+176<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u(n2w 176)val C eq_refl B)as(m & Hp & Space & Lim & -> & Mem & G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Body)as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as <-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply YLD in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YX1 in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(Ycin st z m 176 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End Qwl.

Module QAf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QcN Qa8.
Import Qdy QbB QmU QaN.
Local Opaque Yi guestAst evaluate.
Theorem YblY {F} mark fn body arg sites(start en:state 64 F)msg:
YbDE mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->Ya en(strlit "msg")msg ->
exists p s,clock en<clock s /\List.In p sites /\reached QG.entry_call start p s /\Ya s arg msg /\Yx en=Yx s.
Proof.
intros((D & P) & Header & Off & Initial & Fn & Only & Args)C R Ptr.
destruct(Ygb _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p & s & At & Edge & [Bad|(f & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold YaCu in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc9 _ _ _ _ _ C At Marked)as Member;change(List.In p(YWL fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YJ]in Args,Here;tauto || congruence || intuition congruence).
subst xs;destruct Enter as(vs & A & L & Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as <-|discriminate].
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate].
unfold Ya in Ptr;cbn[set_locals locals]in Ptr;change(Some v=Some(ValWord msg))in Ptr;injection Ptr as ->.
exists p,s;split;[change(clock s-1<clock s);lia|auto].
Qed.
Theorem YbAb {F}(start x:state 64 F)msg:code start=Yi ->
reached QG.entry_call start YnZ x ->Ya x(strlit "msg")msg ->
exists en,clock x=clock en /\reached QG.entry_call start Ycl en /\Ya en(strlit "msg")msg /\Yx x=Yx en.
Proof.
intros C Site Msg;destruct root_parent_chain as(A & B & D & G).
destruct(Yks _ _ _ _ _ A C Site eq_refl)as(s1 & At1 & E1).
destruct(Yks _ _ _ _ _ B C At1 eq_refl)as(s2 & At2 & E2).
destruct(Yks _ _ _ _ _ D C At2 eq_refl)as(s3 & At3 & E3).
destruct(Yks _ _ _ _ _ G C At3 eq_refl)as(en & At & E).
change(child_run(Seq YaUL YaHC)en YaHC s3)in E.
inversion E;subst;match goal with R:evaluate(YaUL,_)=(None,_) |- _=>apply YcN7 in R;subst end.
unfold YaHC in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
unfold Yb5T in E2;inversion E2;subst;unfold Yb5U in E1;inversion E1;subst.
exists en;split;[reflexivity|];split;[exact At|split;[|reflexivity]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem YccK {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycq x ->exists s z,clock x<=clock s /\
reached QG.entry_call start prepared s /\evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\exists w,Ya z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(Ygb _ _ _ D P QG.entry_call start x Ycq Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(YA8 _ _ _ _ Edge)as T1.
apply YbUx in Mark;subst p;unfold YaK7 in Edge;inversion Edge;subst.
destruct(Ygb _ _ _ D1 P1 QG.entry_call start z YaK7 Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(YA8 _ _ _ _ Step)as T2.
apply Ycbe in Mark;subst p.
assert(Mem:Yx z=Yx v /\exists w,Ya z(strlit "snapshot")w).
{ unfold Yaec in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(Ye4 a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YN _ _ Code _ _ R)B)end. }
destruct(Ygb _ _ _ D2 P2 QG.entry_call start v Yaec Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(YA8 _ _ _ _ Before)as T3.
apply YdM8 in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|auto].
Qed.


Theorem Yauc {F}(start s:state 64 F):code start=Yi ->
reached QG.entry_call start prepared s ->exists x u en z ret,clock s<=clock x /\
reached QG.entry_call start YnZ x /\
reached QG.entry_call start(Yh guestFn_frame_open)en /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
Ya en(strlit "kind")(n2w 0) /\ (exists msg,Ya en(strlit "msg")msg /\Ya x(strlit "msg")msg) /\Yx en=Yx x /\ Yx u=Yx z /\
reached QG.entry_call start after_open_site u /\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A & B & D).
destruct(Yks _ _ _ _ _ A C R eq_refl)as(u & Ready & Step);pose proof(YA8 _ _ _ _ Step)as T1;unfold after_open_site in Step;inversion Step;subst.
destruct(Yks _ _ _ _ _ B C Ready eq_refl)as(v & Skip & Next);pose proof(YA8 _ _ _ _ Next)as T2;unfold Y8Y in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(Yks _ _ _ _ _ D C Skip eq_refl)as(x & Open & Call).
pose proof(YA8 _ _ _ _ Call)as T3.
pose proof(YN _ _ C _ _ Open)as Cx;unfold YnZ in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Ye4 msg(eq_sym Sh))as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|];split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold Ya;cbn[set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End QAf.

Module Q6M.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QeA.
Import Qdb Qbz Q4S Qhj.
Definition YbU5:=match Ycbp launch_tail with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YdkK(p:prog 64):=match p with Dec k One(Op asm.Sub[Const w;RField 0 _])_=>bool_decide(k=strlit "regular_budget")&&bool_decide(w=n2w 16777216)|_=>false end.
Definition validated_tail:=match Ybcq with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YlHc:=spine_route YdkK Ybcq.
Definition Yd9K:=spine_route YdkK validated_tail.
Definition Yev1:=YgYG Yatp.
Definition YcHd:=match YbU5 with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YfoH:=match YcHd with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.






Example validation_budget_checked:unique_route YlHc YdkK Ybcq YbU5 /\slot_route(strlit "intrinsic")Yd9K validated_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma YlHn:unique_route Yd9K YdkK validated_tail YbU5.
Proof. exact(proj2(proj1 validation_budget_checked)). Qed.
End Q6M.

Module QbFt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeK Q49 Qay QaH Qa8 QaM Qbu Qci Qbw Qc2 QbU QN QT QJ QY QU Qak Qag.
Open Scope N_scope.

Definition YlVb:=before_mark Yov Yatp.









Local Opaque evaluate Yi Yatp Yex Yh.
Local Lemma single_binding table(fn key:mlstring) (body:prog 64) (m:word 64)pc ls rt:
FLOOKUP table fn=Some([(key,One)],(body,One)) ->
lookup_code table fn[ValWord m]=Some(pc,(ls,rt)) ->
pc=body /\FLOOKUP ls key=Some(ValWord m).
Proof.
intros D;unfold lookup_code;rewrite D;cbn[List.length];destruct(_ && _)%bool;
[intros[= <- <- <-];split;[reflexivity|change(FLOOKUP(FEMPTY |+ (key,ValWord m))key=Some(ValWord m));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]|discriminate].
Qed.
End QbFt.

Module QbvM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD Qc2 QaM Qag.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QeA.
Import Qdb Qbz Q4S Qhj.
Import Q6M QbD.
Import lemmas.
Lemma YhPN {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YbU5 s ->
exists regular floor,FLOOKUP(locals s)(strlit "intrinsic")=Some(YeBP regular floor) /\w2n regular<=16777216.
Proof.
intros C At;pose proof(proj1 validation_budget_checked)as Plan.
destruct(Ye9 _ _ _ _ _ _ Plan C At)as(pre & R & Steps).
change(follows_route(binding_tail::Yd9K)Ybcq pre YbU5 s)in Steps.
destruct Steps as(q & u & [= <-] & Edge & More).
assert(Cp:code pre=Yi)by exact(YN _ _ C _ _ R).
destruct(YoS _ _ _ _ _ _ _ _ _ _ Plan Cp Edge)as(pc & ls & rt & value & z & Enter & B & ->).
destruct Enter as(vs & A & L & _).
assert(Fn:FLOOKUP Yi(strlit "validate_transaction")=Some([(strlit "tx",One);(strlit "sender",One)],(Yh guestFn_validate_transaction,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cp Fn L)as ->.
destruct(Yhmr(set_locals ls(dec_clock pre))_ _ Cp B)as(gas & reg & floor & _ & -> & _ & Cap & _).
exists reg,floor;split;[|lia].
lazymatch type of More with follows_route _ _ ?st _ _=>set(cv:=st)in More end.
rewrite(Yre _ _ _ _(strlit "intrinsic")cv s YlHn(proj2 validation_budget_checked) (eq_trans(evaluate_code_invariant _ _ _ _ B)Cp)More).
unfold cv;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbvM.

Module QboG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Local Opaque guestAst Yi evaluate.
Import QvP QEy QxT Qaf.
Import Qzx Qdb.
Definition YkT2(p:prog 64):=match p with DecCall k One f[]_=>bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")|_=>false end.
End QboG.

Module QvR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.

Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import QaN QAf Q6M QAz QbFt QbvM Qq2.
Local Opaque Yi guestAst evaluate Yjo creation_body YeY.
Lemma YaaC {F} ds p(s:state 64 F)q t:follows_route ds p s q t -> clock t<=clock s.
Proof. intro R;exact(YaH _ _ _ _(Yd3 _ _ _ _ _ R)). Qed.
Lemma YcWH {F}(start last:state 64 F)msg:
code start=Yi ->reached QG.entry_call start Yg0 last ->Ya last(strlit "m")msg ->
(forall s,reached QG.entry_call start Yah6 s ->clock last<=clock s ->mapped s /\Y7 s) ->
YapZ last msg /\Yj last msg 40=panSem.Word(n2w 30000000).
Proof.
intros C Site M Source;destruct(Ye9 _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
destruct(Source en At(YaaC _ _ _ _ _ Steps))as(Map & Arena);rewrite(proj1 Yapt),(proj2 Yapt)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YP _ _ _ _ B Map)as Mu;
destruct(YbcR st _ _(proj1 Map)Arena B)as(m & -> & Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Fact:Yccp false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|discriminate]]]).
destruct(YjhA entry last m Fact Rest)as(_ & Ml & R & G).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as <-;specialize(G eq_refl);split;[apply YgQi;[exact R|unfold Ybh;rewrite G;vm_compute;discriminate]|exact G].
Qed.
Lemma YbgT {F}(start s:state 64 F)msg:mapped start ->
(forall en,reached QG.entry_call start Yah9 en ->clock s<=clock en ->Y7 en) ->
reached QG.entry_call start Ydd s ->Ya s(strlit "m")msg ->Yra s msg.
Proof.
intros Map Source Site Msg;destruct(Ye9 _ _ _ _ _ _ transaction_constructor_route(proj1 Map)Site)as(en & At & Steps).
pose proof(YaaC _ _ _ _ _ Steps)as Earlier.
assert(Me:mapped en)by(split;[exact(YN _ _(proj1 Map)_ _ At)|rewrite(YbN _ _ _ _ At);exact(proj2 Map)]).
change(follows_route(binding_tail::Yddw)Yah9 en Ydd s)in Steps.
destruct Steps as(q & u & [= <-] & Edge & Tail).
destruct(YoS _ _ _ _ _ _ _ _ _ _ transaction_constructor_route(proj1 Me)Edge)as(pc & ls & rt & val & z & Enter & B & ->).
destruct Enter as(vs & _ & L & _);assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
destruct(YbcR(set_locals ls(dec_clock en))z val(proj1 Me)(Source en At Earlier)B)as(m & -> & hp & fp & sp & Ptr & Ord & Below).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st)in Tail end.
assert(Mb:mapped bound)by exact(YP _ _ _ _ B Me).
destruct priced_heap_prefix as(AC & HC & SC & LC).
pose proof(Yre _ _ _ _(strlit "m")bound s YffZ LC(proj1 Mb)Tail)as LocalM.
unfold Ya in Msg;rewrite LocalM in Msg;unfold bound in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg;injection Msg as ->.
pose proof(YxG _ _ _ _ _ bound s YffZ SC(proj1 Mb)Tail)as Path.
assert(Ab:Y7 bound)by(exists hp,fp,sp;split;[exact Ptr|exact Ord]).
destruct(Ybcd _ _ _ _ _ _ Yhk6 Path AC Mb Ab)as(hp2 & fp2 & sp2 & P2 & O2).
destruct(YfW _ _ _ _ _ Path)as(last & E & Same);change(evaluate(YffV,bound)=(None,last))in E.
set(low:=w2n msg+176).
assert(Low:YaG low(globals bound))by(exists hp;split;[exact(proj1 Ptr)|change(low<=w2n hp<=scratchStart);unfold YbK in Ord;lia]).
destruct(Yp8 _(Ytr low)_(YapD low)_ HC bound last None Mb Low E Logic.I)as(out & G & Limit).
pose proof(f_equal snd Same)as Gl;change(globals last=globals s)in Gl;rewrite Gl,(proj1 P2)in G;injection G as <-.
exists hp2,fp2,sp2;auto;unfold low in *;tauto.
Qed.


Lemma Yjwt {F}(start last:state 64 F)msg:code start=Yi ->
reached QG.entry_call start(YtD(strlit "process_message"))last ->
Ya last(strlit "msg")msg ->
(forall s ptr,clock last<=clock s ->reached QG.entry_call start Yjo s ->Ya s(strlit "msg")ptr ->YapZ s ptr) ->
Ya6o last msg.
Proof.
intros C At Msg Source;destruct(Ye9 _ _ _ _ _ _ ordinary_route_checked C At)as(entry & R & Steps).
pose proof(YaaC _ _ _ _ _ Steps)as Earlier.
change(follows_route(YqV++[seq_first;conditional_no])Yjo entry(YtD(strlit "process_message"))last)in Steps.
destruct(YQt _ _ _ _ _ _ Steps)as(p & u & Prefix & Suffix).
pose proof(Yaog entry u p(YN _ _ C _ _ R)Prefix)as eq_slot.
destruct eq_slot as(L & ->);apply YeNo in Suffix;subst last.
assert(Me:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite <-L;exact Msg).
destruct(YgwZ entry u _ msg(YN _ _ C _ _ R)Me(Source entry msg Earlier R Me)Prefix)as(_ & _ & Fund).
exact(YfpP _ _ Fund).
Qed.




Import QboG Qwj.
Definition Ybec {F}(start:state 64 F)threshold:=forall p s,
(p=Yah6 \/p=Yah9) ->reached QG.entry_call start p s ->
threshold<=clock s ->Y7 s.
End QvR.

Module Q8S.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QvR QLm.
Import QaY.
Fixpoint message_field_writes(p:prog 64):bool:=match p with
| Seq a b=>message_field_writes a &&message_field_writes b
| panLang.Skip=>true
| Store(Op asm.Add[Var Local key;Const off])_=>bool_decide(key=strlit "m") && (w2n off <? 176)
|_=>false end.
End Q8S.

Module Q0m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb Qbd QaM Qd3 Qdf Qam QcN.
Import panProps.
Definition Ydg2:=Op asm.Add[panLang.Load One(increment(strlit "tx")(n2w 208));
Panop Mul[Var Local YLQ;panLang.Const(n2w 24)]]:exp 64.
Definition YLX:=match YWa with While _ row=>row|_=>panLang.Skip end.
Definition YfnL:=panLang.Assign Local(strlit "nkeys")(Op asm.Add[Var Local(strlit "nkeys");panLang.Load One(increment(strlit "acc")(n2w 16))]):prog 64.
Example address_row_code:YLX=Dec(strlit "acc")One Ydg2
(Seq Yadv(Seq YfnL YeeX)).
Proof. reflexivity. Qed.
Definition Y24 {F}(s:state 64 F)(tx records array tab:word 64)(count:N):=
memory s(tx+n2w 208)%w=panSem.Word records /\ w2n(tx+n2w 208)%w+8<=w2n array /\
forall j,j<count ->let row:=Ygh records(n2w j)24 in
w2n row+8<=w2n array /\exists k,memory s row=panSem.Word k /\w2n k+27<=w2n tab.
Lemma YemL {F}(s t:state 64 F)tx records array tab n:
Y24 s tx records array tab n ->
(forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->
Y24 t tx records array tab n.
Proof.
intros(V & Low & Rows)Keep;split;[rewrite Keep by exact Low;exact V|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B & k & K & L);split;[exact B|exists k;rewrite Keep by exact B;auto].
Qed.
Lemma Yd8X {F}(s:state 64 F)tx records j v:
Ya s(strlit "tx")tx ->Ya s YLQ(n2w j) ->
memory s(tx+n2w 208)%w=panSem.Word records ->eval s Ydg2=Some v ->
v=ValWord(Ygh records(n2w j)24).
Proof.
intros T I Cell V;destruct(YDM s _ _ _ V)as(p & q & L & Scale & ->).
pose proof(Ym5 _ _ _ _(Ybc s _ _ _ T)L)as W;rewrite Cell in W;injection W as <-.
cbn[eval extra.OPT_MMAP]in Scale;rewrite I in Scale;change(Some(ValWord(n2w j*n2w 24)%w)=Some(ValWord q))in Scale;injection Scale as <-;reflexivity.
Qed.
Theorem YfnV {F}(s t:state 64 F)tx records array tab n j:
Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s YLQ(n2w j) ->
Y24 s tx records array tab n ->YaFU s tab array(j+1) ->
j<n ->w2n array+(n+1)*8<=w2n tab ->
evaluate(YLX,s)=(None,t) ->
Y24 t tx records array tab n /\YaFU t tab array(j+2) /\
Ya t YLQ(n2w(j+1)).
Proof.
intros T A I Rows Old J Room Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(Yd8X s tx records j v T I C V)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya3 _ _ _ _ Body)as(u & Put & Tail);destruct(Ya3 _ _ _ _ Tail)as(z & Bump & Next).
destruct(YcU _ _ _ _ Bump)as(w & _ & ->);destruct(YcU _ _ _ _ Next)as(w2 & _ & ->).
pose proof(All j J)as(_ & key & Cell & KeyLow).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yav;[discriminate|exact A]).
assert(Ie:Ya en YLQ(n2w j))by(apply Yav;[discriminate|exact I]).
assert(Re:Ya en(strlit "acc")(Ygh records(n2w j)24))by apply YaS.
pose proof(YjuJ en u tab array j _ key Ae Ie Re Cell ltac:(lia)KeyLow Old Put)as Extended.
assert(Dst:eval en Y5T=Some(ValWord(Ygh array(n2w(j+1))8))).
{ cbn[Y5T eval extra.OPT_MMAP];rewrite Ae,(Ybc en _ _ _ Ie),word_add_n2w.
unfold Ygh;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybc en _ _(n2w 0)Re)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put)as(_ & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite Ybbu in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(YemL s u tx records array tab n(conj C(conj Low All))Below)|split;[exact Extended|]].
pose proof(YhS YLQ YLX 1 eq_refl s _ I)as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
End Q0m.

Module QVE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Q0m QaP.
Definition Ybt4:=Cmp asm.Less(Var Local YLQ)(Var Local(strlit "nal")):exp 64.
Lemma YeFY {F}(s:state 64 F)j n:w2n(n2w j:word 64)=j ->w2n(n2w n:word 64)=n ->
j<=n ->n<INT_MIN 64 ->Ya s YLQ(n2w j) ->Ya s(strlit "nal")(n2w n) ->
eval s Ybt4=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros J Nn Le Small I Nl;cbn[eval Ybt4];rewrite I,Nl;cbn[ValWord word_cmp].
rewrite word_lt_Zs;unfold Zs;rewrite J,Nn;destruct(N.leb_spec(INT_MIN 64)j);[lia|];destruct(N.leb_spec(INT_MIN 64)n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
End QVE.

Module Qdiu.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU.
Lemma YlR3 {F}(s:state 64 F)n i:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->n<dimword 64 ->
eval s(fst(fst YbHJ))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybc _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n((i+136)mod dimword 64)),(N.leb_spec((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem YlR2 {F} base n:forall(s t:state 64 F)i,
code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(YXF,s)=(None,t) ->
exists stop,Ya t(strlit "i")(n2w stop) /\stop<=n /\n-stop<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,Yh8(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intro s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t i C Nw I B Le Fit E;unfold YXF in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YlR3 s n i Nw I Fit)in E;destruct(N.leb_spec((i+136)mod dimword 64)n)as[More|Done].
2:{ injection E as <-;exists i;split;[exact I|split;[exact Le|split;[|auto]]].
destruct(N.lt_ge_cases(i+136)(dimword 64));[rewrite N.mod_small in Done by lia;lia|lia]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ywh hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YEy])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(v & Call & Next).
pose proof(Yhv _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
pose proof(evaluate_clock _ _ _ _ Body)as Dec.
destruct(YcU _ _ _ _ Next)as(w & V & ->);rewrite(Ybc _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(j:=(i+136)mod dimword 64).
assert(Cast:(n2w j:word 64)=n2w(i+136))by(unfold j;pose proof(n2w_w2n(n2w(i+136):word 64))as R;rewrite w2n_n2w in R;exact R).
rewrite <-Cast in Inext;apply N.eqb_neq in Tick;change(clock next<=clock s-1)in Dec.
destruct(IH(clock next)ltac:(lia)next eq_refl t j(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)
ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)Inext ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)
as(k & Id & Bound & Small & Later & Keep).
exists k;split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YdYz(dec_clock s)v(local_arg "stp")YEy base C B Call frame D Own).
Qed.
End Qdiu.

Module Q55.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Import Qee QO4 QaDg QaES ProtectedGlobal Qa2 QA2 Qak QaJ QZ.
Import alignment.
Import Qff Qat.
Import QaWA QN.
Import Qrn Qdiu.
Lemma YlQW {F} (s t:state 64 F)st pad out n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Ybfq,s)=(Some(panSem.Return ret),t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & last & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
destruct(Ydl YXF Yb8N entry last ret(fun a b v R=>Ywh YXF eq_refl a b _ R)Body)as(u & Loop & Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlR2 st n entry u 0 C Ns Z S ltac:(lia)Fit Loop)as(stop & Idx & Le & Small & Other & W).
pose proof(YbD(strlit "keccak_pad")_(@Ybw F _ 6)YXF eq_refl entry u None C Loop)as Gu.
refine(Yexx u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YdCI frame st Rs(proj1 P))Own).
Qed.
Theorem YlQV {F} (s t:state 64 F)st pad out n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yt1,s)=(Some(panSem.Return ret),t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change Yt1 with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ybgp Ybfq))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value & last & V & Body & ->).
cbn[eval]in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in *.
destruct(YaB Ybgp _ entry last ret eq_refl Body)as(u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ydnn entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu & W).
pose proof(Yhv _ _ _ _ Clear)as Lu.
refine(YlQW u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YaHj entry u _ _ W frame(proj1 P)Own).
Qed.

Lemma Yi0k {F} (s t:state 64 F)src len dst st pad out n:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(YlQV entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma Ydyv {F}(s t:state 64 F)src len dst:
code s=Yi ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
exists w,eval s len=Some(ValWord w).
Proof.
intros C Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval s src)as[x|]in Args;[|discriminate Args].
destruct(eval s len)as[y|]eqn:L in Args;[|discriminate Args];destruct(eval s dst)as[z|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:OK in Look;[|discriminate Look].
apply Bool.andb_true_iff in OK as[_ Shapes];apply bool_decide_spec in Shapes;inversion Shapes as[|? ? ? ? _ Rest];subst.
inversion Rest as[|? ? ? ? Sy _];subst;destruct y as[[w]| |];try discriminate Sy;exists w;exact L.
Qed.
End Q55.

Module Q9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb Qbd QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Q0m QVE QaZ QJ Qbd.
Import QaL Qee Qff QnW QbY Q4g Qdb.
Import alignment.
Import Q55.
Definition YlUH(array bound:word 64) (n:N):heap_assertion.
Proof.
refine {|cells:=fun cell=>exists j,j<n /\cell=Ygh array(n2w j)8;
holds:=fun mem=>forall j,j<n ->let slot:=Ygh array(n2w j)8 in
w2n slot+8<=w2n bound /\exists k,mem slot=panSem.Word k /\w2n k+27<=w2n bound|}.
intros mem next Same Old j J;destruct(Old j J)as(Low & k & W & K);split;[exact Low|exists k;rewrite Same;[auto|exists j;auto]].
Defined.
End Q9a.

Module QZW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb Qbd QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Q0m QVE QaZ QJ Qbd.
Definition YA2:=match find_binding(strlit "al_keys")Yar with Some b=>b|_=>panLang.Skip end.
Definition Y7a:=match find_binding(strlit "al_addrs")Yar with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition YaL6:=[seq_second;declaration_tail;declaration_tail;seq_second].
Example address_builder_code:Y7a=
Seq YbeM(Dec(strlit "nkeys")One(panLang.Const(n2w 0))(Dec YLQ One(panLang.Const(n2w 0))(Seq YWa YA2))).
Proof. reflexivity. Qed.
End QZW.

Module Q7C.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import QaY Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.






Definition YjGg:=path_mark Yhje YNC.








Fixpoint write_receipt_fields(fs:list(N*exp 64)):prog 64:=match fs with
|[]=>Seq panLang.Skip panLang.Skip|(off,e)::tail=>Seq(Store(increment(strlit "te")(n2w off))e)(write_receipt_fields tail)end.
End Q7C.
