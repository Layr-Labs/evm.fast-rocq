From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0013 ProofBatch0012 ProofBatch0043 ProofBatch0014 ProofBatch0004 ProofBatch0005 ProofBatch0037 ProofBatch0011 ProofBatch0009 ProofBatch0015 ProofBatch0039 ProofBatch0038 ProofBatch0036 ProofBatch0047 ProofBatch0054 ProofBatch0046 ProofBatch0022 ProofBatch0026 ProofBatch0030 ProofBatch0042 ProofBatch0018 ProofBatch0044 ProofBatch0035 ProofBatch0053 ProofBatch0024 ProofBatch0051 ProofBatch0031 ProofBatch0001 ProofBatch0049 ProofBatch0023 ProofBatch0007 ProofBatch0016 ProofBatch0034 ProofBatch0028 ProofBatch0052 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0003 ProofBatch0010 ProofBatch0041 ProofBatch0019 ProofBatch0027 ProofBatch0045 ProofBatch0033 ProofBatch0020 ProofBatch0008.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.

Module QoG.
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
Import QQ Qaj QaD Qcg QQ9 Qaf QaU Qat QZ Qag Qbl Qf8 QT QN QCE Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa Qsh QcM Qbt Qac QaM Qau QaY.
Import Qauj Qbx Qcu QFa QaL QcA Qao QaA QaU Qa0.
Import Qoi QaE QaG QZ Qae QaI.
Import Qjj Quy.
Definition journal_guard:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 4)]) Skip.
Definition publish_journal:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")])(panLang.Return(Const(n2w 0)))).
Definition journal_slot(log n:word 64):word 64:=(log+n*n2w 32)%w.
Definition journal_slot_exp:exp 64:=Op asm.Add[Var Global(strlit "journal");Panop panLang.Mul[Var Global(strlit "journal_n");Const(n2w 32)]].
Lemma guard_has_room {F}(s t:state 64 F)cap:code s=guest_table ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(journal_guard,s)=(None,t) ->
t=s /\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold journal_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(trap_no_success s t _ None C E).
Qed.
Lemma journal_slot_range(log n:word 64):w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
w2n(journal_slot log n)=w2n log+w2n n*32 /\ w2n(journal_slot log n)+32<=w2n log+journal_bytes.
Proof.
intros N Fit;unfold journal_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32 || idtac;
change(journal_capacity)with 524288 in *;change(journal_bytes)with 16777216 in *;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma journal_slot_eval {F}(s:state 64 F)log n:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->eval s journal_slot_exp=Some(ValWord(journal_slot log n)).
Proof. intros G N;cbn[journal_slot_exp eval extra.OPT_MMAP];rewrite G,N;change(Some(ValWord(log+(n*n2w 32+n2w 0))%w)=Some(ValWord(journal_slot log n)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma journal_fields_bindings {F}(s:state 64 F) t kc x y:
FLOOKUP(locals s)(strlit "t")=Some(Val t) ->FLOOKUP(locals s)(strlit "kc")=Some(Val kc) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
forall(u:state 64 F) off e,locals u=locals s ->List.In(off,e)journal_fields ->exists w,eval u e=Some(Val w).
Proof.
intros T K O u off e L [E|[E|[E|[E|[]]]]];injection E as <- <-;cbn[eval];rewrite L;first[exists t;exact T|exists kc;exact K|rewrite O;first[exists x;reflexivity|exists y;reflexivity]].
Qed.
End QoG.

Module QaEN.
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
Import QT QU Qba QaG QaE Quy QoG QaL QJ Qac QN QaU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation append_record:=(Dec(strlit "r")One journal_slot_exp(journal_store_list journal_fields publish_journal)).


Theorem journal_record_before_publish {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start append_record s ->evaluate(append_record,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\
locals z=locals s |+(strlit "r",ValWord(journal_slot log n)) /\
writes_within(fun a=>w2n log<=w2n a<w2n log+journal_bytes)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Shape & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
assert(Sizes:forall off e,List.In(off,e)journal_fields ->off+8<=32)by(intros off e [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(u:state 64 F) off e,locals u=locals en ->List.In(off,e)journal_fields ->exists v,eval u e=Some(Val v)).
{ eapply(journal_fields_bindings en table copy x y);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
destruct(returning_journal_stores root start en last journal_fields publish_journal (journal_slot log n) ret Sizes ltac:(lia)
ltac:(apply bind_same) Types In Ev)as(z & Next & Final & L & G & D & B & W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold journal_record_cells;intro Inside;apply Away;lia.
Qed.
End QaEN.

Module Qfx.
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
Import QU Qba QaE QaFO QaEN QoG Quy QaL QQ QJ Qac QN QaU Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition journal_key_length:exp 64:=panLang.Load One(increment(strlit "t")(n2w 0)).
Definition journal_after_guard:=Dec(strlit "klen")One journal_key_length(copied_key_before(Dec(strlit "r")One journal_slot_exp(journal_store_list journal_fields publish_journal))).
Definition journal_older_frame {F}(s t:state 64 F)(hp log:word 64):=forall a,w2n a+8<=w2n hp ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Definition journal_write_frame {F}(s t:state 64 F)(hp next log:word 64):=
forall a,w2n a+8<=w2n hp \/w2n next<=w2n a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Lemma journal_before_increment_frame {F} root(start s t:state 64 F)hp log n tab x y ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start journal_after_guard s ->evaluate(journal_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin next,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(journal_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
exists z,fin,(heap_next hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qfx.

Module Qat4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QY QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Import Qaze Qbj QawT QaX Qar.
Import Qyg Qcr Qe3 Qn8 Qah.
Import Qfl QbI.
Import Qfx.
Lemma tables_across_journal_frame {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp(w_log w) ->
withdrawal_tables t bo arr idx w.
Proof.
intros State Hp Ht Al Span Gl D B W.
pose proof State as(old & a & d & e & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Gr).
unfold heap_ptr_at in Hp,P;rewrite Hp in P;injection P as <-.
assert(H:header_words_frame s t w bo).
{ intros b n cell Header [Lo Hi];apply W.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];try lia.
destruct(Sep(w_log w)journal_bytes(or_intror(conj eq_refl eq_refl)));lia. }
refine(withdrawal_tables_transfer s t bo arr idx w hp next State Hp Ht Al Span Gl D H _);exists a,d,e.
apply(group_older_frame s t hp next (withdrawal_owned w bo arr)(withdrawal_table_list w a d e) Gr (proj1 Span) D B).
intros x Old Away;apply(W x Old);apply(Away (w_log w) journal_bytes);unfold withdrawal_owned,withdrawal_regions,journal_output_regions;auto 8.
Qed.
End Qat4.

Module Qax5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QY QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Import Qaze Qbj QawT QaX Qar.
Import Qyg Qcr Qe3 Qn8 Qah.
Import Qfl QbI.
Lemma withdrawal_set_bounds {F}(s:state 64 F)bo arr idx w hp:
withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->forall b n,withdrawal_owned w bo arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(old & a & d & e & P & _ & _ & _ & _ & _ & _ & _ & Low & Key & Past & Gap & Fit & Floor & BGap & Bt & Lr & Lw & Ls & End & _)H.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;change(w2n sponge_frontier)with 2701132496 in Floor.
intros b n [[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];change(w2n(n2w sourceBase:word 64))with 2701131776 in *;change sourceBase with 2701131776 in *;change journal_bytes with 16777216 in *;lia.
Qed.
Lemma withdrawal_key_segment w bo arr (key:word 64):sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
forall cell,query_words key 20 cell ->exists b n,withdrawal_owned w bo arr b n /\contained_word b n cell.
Proof.
intros Lo Hi cell(j & J & ->);exists(n2w sourceBase),(w2n(w_bs w)-sourceBase);split;[unfold withdrawal_owned,withdrawal_regions;auto 8|].
unfold contained_word;rewrite(query_cell_address key 20 j)by(pose proof(w2n_lt(w_bs w));lia).
change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in *;lia.
Qed.
Theorem withdrawal_set_keeps_tables {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Select Low Before T K V Run.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & _ & _ & _ & _ & _ & _ & _ & _ & Group).
pose proof(withdrawal_set_bounds s bo arr idx w hp State Hp)as Bounds;pose proof(withdrawal_key_segment w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=address_table dest a \/target=address_table dest d \/target=address_table dest e ->
(forall q,List.In q others ->table_address target<>table_address q) ->
(forall q,List.In q(target::others) ->List.In q(withdrawal_table_list w a d e)) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop(withdrawal_owned w bo arr)(replace_arrays target new::others) /\header_words_frame s t w bo).
{ intros target others Which Diff Included.
assert(Group':instance_group s hp(withdrawal_owned w bo arr)(target::others))by(exact(same_table_members _ _ _ _ _ Included Group)).
assert(Addr:table_address target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:table_bytes target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(insert_in_table_group s t hp (withdrawal_owned w bo arr) target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b & n & O & C);exists b,n;split;[left;exact O|exact C])
ltac:(rewrite Bytes;exact Span) Hp Al Fit M ltac:(rewrite Addr;exact T) K V Run)
as(stop & new & H & A & R & Gr & Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Head C;apply(Frame b n cell);[left;exact(header_segment_owned _ _ _ _ _ Head)|exact C]. }
assert(Final:forall stop a' d' e',heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
instance_group t stop(withdrawal_owned w bo arr)(withdrawal_table_list w a' d' e') ->header_words_frame s t w bo ->withdrawal_tables t bo arr idx w).
{ intros stop a' d' e' P A Sz G W;eapply(withdrawal_tables_transfer s t bo arr idx w hp stop State Hp P A Sz (set_frames_withdrawal_globals s t ret(proj1 M) Run)(proj1(evaluate_invariants _ _ _ _ Run))W);exists a',d',e';exact G. }
Ltac instance_diff:=intros q [<-|[<-|[]]] Eq;apply(f_equal w2n)in Eq;cbn[address_table table_address]in Eq;lia.
Ltac members:=intros q;cbn[withdrawal_table_list List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work (address_table(w_bt w)a)[address_table(w_rd w)d;address_table(w_wr w)e](or_introl eq_refl)ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
exact(Final stop new d e H A Span' G W).
- destruct(Work (address_table(w_rd w)d)[address_table(w_bt w)a;address_table(w_wr w)e](or_intror(or_introl eq_refl))ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
refine(Final stop a new e H A Span' _ W);eapply same_table_members;[|exact G];members.
- destruct(Work (address_table(w_wr w)e)[address_table(w_bt w)a;address_table(w_rd w)d](or_intror(or_intror eq_refl))ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
refine(Final stop a d new H A Span' _ W);eapply same_table_members;[|exact G];members.
Qed.
End Qax5.

Module Qaoj.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import QDD Qa1r QaZ8 Qae Qad QaB QaZ.
Import Qa5l QazR QaA QoP QSH QU.
Import Qao QaK7 QaD Qa5m QaSu Qao0 QaoG QaYR Qi1 QSP Q5T QG QJ Qaf Qau QcA Qab Qa32.
Import Qe3 Qms Q3j.
Import QaIy QZ QY Qdr QG1.
Definition deposit_heap_frame {F}(root s:state 64 F)(floor hp:word 64):=
globals s=globals root |+(strlit "heap_ptr",ValWord hp) /\
forall a,w2n a+8<=w2n floor ->memory s a=memory root a.
Definition deposit_loop_state {F}(root s:state 64 F)floor:=exists base used cap hp,
has_word s(strlit "dep")base /\has_word s(strlit "dep_n")used /\has_word s(strlit "dep_cap")cap /\
deposit_buffer_bounds floor base used cap hp /\deposit_heap_frame root s floor hp.
Lemma deposit_frame_output {F}(s t:state 64 F) bo arr idx floor hp:
heap_ptr_at s floor ->request_output_state s bo arr idx ->deposit_heap_frame s t floor hp ->
w2n floor<=w2n hp<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
request_output_state t bo arr idx.
Proof.
intros Q (old & buf & bs & tab & H & Sk & Low & Gap & (Bo & Bound & (cap & Pc & Fits & Hi) & Cells) & Rows) (G & W) Size D B.
unfold heap_ptr_at in Q,H;rewrite Q in H,Pc;injection H as <-;injection Pc as <-.
exists hp,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact Bo|split;[exact Bound|split;[exists hp;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]|]]].
intros off v Member;destruct(Cells _ _ Member)as(Sz & Dom & V);split;[exact Sz|split;[rewrite D;exact Dom|unfold gas_cell;rewrite W;[exact V|rewrite frame_slot_offset by(pose proof(w2n_lt floor);lia);lia]]].
- apply(enlarge_block_cap t floor hp bs tab _);[|lia].
apply(block_middle_frame s t floor bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact D|exact B|intros;apply W;assumption].
Qed.
Lemma deposit_frame_allocate {F}(root s t:state 64 F)floor hp next:
deposit_heap_frame root s floor hp ->globals t=globals s |+(strlit "heap_ptr",ValWord next) ->
memory t=memory s ->deposit_heap_frame root t floor next.
Proof.
intros(G & W)New Mem;split;[rewrite New,G;apply fmap_ext;intro x;rewrite !FLOOKUP_UPDATE;destruct(decide _);reflexivity|intros a A;rewrite Mem;exact(W a A)].
Qed.
Lemma deposit_frame_write {F}(root s t:state 64 F)floor hp low len:
deposit_heap_frame root s floor hp ->globals t=globals s ->w2n floor<=low ->
unchanged_around_bytes s t low len ->deposit_heap_frame root t floor hp.
Proof. intros(G & W)New Order Write;split;[congruence|intros a A;rewrite Write by(left;lia);exact(W a A)]. Qed.
End Qaoj.

Module Q06.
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
Import QT QU QZ Qeg QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition after_account_lookup:=match function_body guestFn_create_ether with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition after_account_copy:=match after_account_lookup with Seq _ q=>q|_=>Skip end.
Definition account_copy_call:=match after_account_lookup with Seq p _=>p|_=>Skip end.
Definition after_account_add:=match after_account_copy with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition commit_balance:=match after_account_add with Seq _ q=>q|_=>Skip end.
Lemma return_bind_width {F} key sh f args q(s t:state 64 F)rv vs pc ls rt val z:
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return rv),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh.
Proof. intros Run A L B;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,L in Run;destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,B in Run;destruct(_ && _)%bool eqn:Check;[apply andb_true_iff in Check as(X & _);apply bool_decide_spec in X;exact X|discriminate Run]. Qed.
Lemma copied_balance_store {F}(s t:state 64 F)hp v:
has_word s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->
w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros A V Shape Room Run;set(dst:=(hp+n2w 8)%w).
assert(E:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])=Some(ValWord dst)).
{ cbn[eval extra.OPT_MMAP];unfold has_word in A;rewrite A;change(Some(ValWord(hp+(n2w 8+n2w 0))%w)=Some(ValWord dst));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Off:w2n dst=w2n hp+8)by(apply frame_slot_offset;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Ev;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Ev;rewrite V in Ev;injection Ev as <-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]). rewrite Len,Size,Shape;reflexivity. }
destruct(bounded_store_effect _ (Var Local(strlit "nb")) s t None dst 32 E ltac:(lia) Width Run)as(G & W);split;[exact G|intros a Old;apply W;left;lia].
Qed.
End Q06.

Module Qass.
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
Import Qbl QaA QT Q06 QU QaE Qfx QoG QQ Qbp QJ Qac Qey QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition before_journal_guard:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq journal_guard journal_after_guard).
Example journal_set_shape:function_body guestFn_jset=before_journal_guard.
Proof. reflexivity. Qed.
Lemma jset_before_publication_frame {F} root(start s t:state 64 F)hp log tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->reached root start (function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin next n,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\journal_write_frame s z hp next log /\
forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(journal_before_increment_frame root start b last hp log n tab (Word x)(Word y) ret Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb Old V Tail)
as(z & fin & h & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,h,n;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qass.

Module Qhr.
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
Import QQ Qaj QaD Qcg QQ9 Qaf QaU Qat QZ Qag Qbl Qf8 QT QN QCE Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa Qsh QcM Qbt Qac QaM Qau QaY.
Import Qauj Qbx Qcu QFa QaL Qao QaA QaU Qa0.
Import Qoi QaE QaG QZ Qae QaI.
Import Qjj Quy.
Import QoG QaB.
Import Qey Qfo QlJ Qaoj Qad Qhl QcS Qa9 QaEN.

Import Qfx Q06 Qbp.
Import Qass QcA.
Import alignment.
Definition journal_increment:prog 64:=Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]).
Definition journal_set_call:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]:prog 64.
Theorem returning_jset_writer_frame {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reached root start (function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(jset_before_publication_frame root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.

Theorem returning_jset_writer {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reached root start (function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_older_frame s en hp log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(returning_jset_writer_frame root start s t hp log tab key val ret M H Fit Bound J Cap T K V At Run)
as(en & fin & rv & next & n & Visit & Tail & Frame & Clock & T' & K' & V' & Align & Span & Count & Names & Domain & Byte & Write).
exists en,fin,rv,next,n;repeat first[assumption|split].
intros a Low Away;exact(Write a(or_introl Low)Away).
Qed.
End Qhr.

Module QaIz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QY QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Import Qaze Qbj QawT QaX Qar.
Import Qyg Qcr Qe3 Qn8 Qah.
Import Qfl QbI.
Import Qfx.
Import Qat4 Qax5 Qhr Qab.
Theorem withdrawal_jset_keeps_tables {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(withdrawal_set_keeps_tables en fin bo arr idx w dest key val rv (path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call)as Out.
change(withdrawal_tables(state_frame t)bo arr idx w);rewrite Frame;exact Out.
Qed.
End QaIz.

Module QaGo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QY QZ.
Import QfE QaE Qazv Qdi QaJ Qbw QaS QaG.
Import Qaze QawT QaX Qar.
Import Qyg Qcr Qe3 Qn8 Qah.
Import Qfl QbI.
Import Qfx.
Import Qb4 Qbj Qayy QNK.
Lemma withdrawal_tables_empty {F}(s:state 64 F)bo arr idx w:withdrawal_tables s bo arr idx w ->empty_transaction_storage s.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Slot & (Root & Count) & _).
exists(w_ts w),(w_storage w);auto.
Qed.
End QaGo.

Module Qar5.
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
Import QQ Qaj QaD Qcg QQ9 Qaf QaU Qat QZ Qag Qbl Qf8 QT QN QCE Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa Qsh QcM Qbt Qac QaM Qau QaY.
Import Qauj Qbx Qcu QFa QaL QcA Qao QaA QaU Qa0.
Section ReturnPost.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.


Definition data_stable (P:state 64 F->Prop):=forall s t,memory t=memory s ->globals t=globals s ->
memaddrs t=memaddrs s ->be t=be s ->P s ->P t.






End ReturnPost.
End Qar5.

Module QtO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Import Qaze Qbj QawT QaX Qar.
Import Qyg Qcr Qe3 Qn8 Qah.
Import Qfl QbI.
Import Qfx.
Import Qat4 Qax5 Qhr Qab.
Import QaIz QaGo Qar5 Qau Qaj QY.
Lemma withdrawal_tables_same {F} bo arr idx w:@data_stable F(fun s=>withdrawal_tables s bo arr idx w).
Proof.
intros s t Mem G D B St;pose proof St as(hp & a & d & e & H & Al & Hi & Rest).
apply(tables_across_journal_frame s t bo arr idx w hp hp St H);[unfold heap_ptr_at;rewrite G;exact H|exact Al|lia|intros k _;now rewrite G|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Definition withdrawal_table_field name off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit name);Const(n2w off)]).
Lemma withdrawal_field_value {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->leaf_table_slot s base off tab ->
eval s(withdrawal_table_field name off)=Some(ValWord tab).
Proof.
intros G(D & V);cbn[withdrawal_table_field eval extra.OPT_MMAP];rewrite G.
change(mem_load One (base+(n2w off+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold gas_cell in V;now rewrite V|contradiction].
Qed.
Inductive withdrawal_writer:=BlockRead|TransactionRead|TransactionWrite.
Definition writer_field f:=match f with BlockRead=>withdrawal_table_field "bs" 72|TransactionRead=>withdrawal_table_field "ts" 8|TransactionWrite=>withdrawal_table_field "ts" 16 end.
Definition writer_table w f:=match f with BlockRead=>w_bt w|TransactionRead=>w_rd w|TransactionWrite=>w_wr w end.
Definition writer_function f:=match f with TransactionWrite=>strlit "jset"|_=>strlit "htab_set" end.
Definition writer_body f:=match f with TransactionWrite=>function_body guestFn_jset|_=>function_body guestFn_htab_set end.
Definition withdrawal_write_call f key v:=Call(Some(None,None))(writer_function f)[writer_field f;key;v].
Example withdrawal_writer_lookup:forall f,FLOOKUP guest_table(writer_function f)=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(writer_body f,One)).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma withdraw_write_return {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(withdrawal_tables z bo arr idx w);destruct f;
first[exact(withdrawal_set_keeps_tables en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_keeps_tables en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QtO.

Module QLE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Import Qaze Qbj QawT QaX Qar.
Import Qyg Qcr Qe3 Qn8 Qah.
Import Qfl QbI.
Import Qfx.
Import Qat4 Qax5 Qhr Qab.
Import QaIz QaGo Qar5 Qau Qaj QY.
Import alist.
Import QtO Qbx Qa1 QfB.
Definition withdraw_call f args:=Call(Some(None,None))f args:prog 64.
Lemma withdraw_unary {F}(s t:state 64 F)f e name body arg:
code s=guest_table ->FLOOKUP guest_table f=Some([(name,One)],(body,One)) ->eval s e=Some(ValWord arg) ->
evaluate(withdraw_call f[e],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\has_word en name arg /\
state_frame en=state_frame s /\state_frame t=state_frame fin.
Proof.
intros C Fn V Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & A & L & E & _ & ->).
change(extra.OPT_MMAP(eval s)[e]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;split;[exact E|split;[|auto]];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;destruct(decide _);congruence.
Qed.
Lemma withdraw_binary {F}(s t:state 64 F)f e1 e2 body addr val:
code s=guest_table ->FLOOKUP guest_table f=Some([(strlit "addr",One);(strlit "a",One)],(body,One)) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(withdraw_call f[e1;e2],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\has_word en(strlit "addr")addr /\has_word en(strlit "a")val /\
state_frame en=state_frame s /\state_frame t=state_frame fin.
Proof.
intros C Fn V1 V2 Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & A & L & E & _ & ->).
change(extra.OPT_MMAP(eval s)[e1;e2]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V1,V2 in A;injection A as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;exact(conj E(conj eq_refl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma tables_at_frame {F}(s t:state 64 F)bo arr idx w:state_frame t=state_frame s ->withdrawal_tables s bo arr idx w ->withdrawal_tables t bo arr idx w.
Proof. intros E S;change(withdrawal_tables(state_frame t)bo arr idx w);rewrite E;exact S. Qed.
Lemma set_account_withdrawal {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
apply(tables_at_frame u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact(withdraw_write_return s u bo arr idx w TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_tables {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exact(tables_at_frame fin t _ _ _ _ Exit(set_account_withdrawal en fin bo arr idx w addr val rv Me(tables_at_frame s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
End QLE.

Module Qwb.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb Qeb Qb9.


Import Qnm Qbx.
Import Qdu QaA.
Import QlX QQ9 Qq5.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qj3 Qao.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qb7 Qsq QfB.
Local Abbreviation opttail:=(after_account_mark(function_body guestFn_get_account_optional)).
Theorem optional_tail_reached_or_mark {F} root(start s t:state 64 F) addr val:
reached root start opttail s -> code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(opttail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists mark done_ fin rv,
state_frame mark=state_frame s /\has_word mark(strlit "addr")addr /\evaluate(mark_read_call 8 "addr",mark)=(None,done_) /\
reached root start block_lookup_tail done_ /\evaluate(block_lookup_tail,done_)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin.
Proof.
intros At C Key Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & v & mid & last & A & L & _ & Get & Post & Tail & Final).
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a")))),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Test in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;rewrite Final;exact Frame.
- change(evaluate(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),after)=(Some(panSem.Return val),last))in Tail.
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
assert(Go:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Test;reflexivity]. }
assert(Fn:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(unary_forward_return root start after last _ _ _ _ _ addr _ val Go ltac:(rewrite Ca;exact Fn) K Tail)as(m & f & v' & Pre & A' & Entry & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(z & Mark & Rest).
right;exists m,z,f,v';split;[rewrite Entry;exact Frame|split;[exact A'|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qwb.

Module Qiq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav.
Import QoP Qms Qaj0 Qdr QfV QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Import Qaze Qbj QawT QaX Qar.
Import Qyg Qcr Qe3 Qn8 Qah.
Import Qfl QbI.
Import Qfx.
Import Qat4 Qax5 Qhr Qab.
Import QaIz Qar5 Qau Qaj QY.
Import QtO Qbx Qa1.
Import QLE QNK QaGo Qbl Qag QbQ QfB.
Import Qwb Qhy Qb7 QaY Qaa QlX.
Import Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk QaPK.
Import SourceSemantics.
Import Qcc.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qak.
Local Opaque guestAst guest_table.
Theorem withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->withdrawal_tables last bo arr idx w.
Proof.
intros D start At St Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & Sto & Root & Sep & Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(withdrawal_tables_transfer en last bo arr idx w hp next St Hp H Align Span).
- intros key In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run).
- exact Dom.
- intros b n x Header [Lo Hx];apply Old;destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exists a,d,e;apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros row b n x In Seg [Lo Hx];destruct(instance_span en hp row b n (proj1(proj1 Gr row In))Seg)as(L & R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[table_address address_table]in L;lia.
Qed.
End Qiq.

Module QfF.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Lemma active_table_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia.
Qed.
End QfF.

Module QuC.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Lemma owned_message_tables_frame {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) hp stop:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
pose proof(proj2(instance_span s hp r b len (proj1(proj1 Gr r I))Seg));apply Keep;lia.
Qed.

Lemma message_tables_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(owned_message_tables_frame s t bs tx msg fence first _ hp stop). Qed.
End QuC.

Module Qbk.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import QfF QuC.
Record table_heap_frame {F}(s t:state 64 F)(hp stop:word 64):Prop:={
table_heap_before:heap_ptr_at s hp;
table_heap_after:heap_ptr_at t stop;
table_heap_aligned:aligned 3 stop;
table_heap_span:w2n hp<=w2n stop<=w2n heap_limit;
table_block_pointer:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs");
table_transaction_pointer:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts");
table_memory_domain:memaddrs t=memaddrs s;
table_byte_order:be t=be s;
table_older_words:forall a,w2n a+8<=w2n hp ->memory t a=memory s a
}.
Lemma frame_message_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G [H E A Span B T D By W];exact(message_tables_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
Lemma frame_block_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->table_heap_frame s t hp stop ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof. intros G [H E A Span B T D By W];exact(active_table_frame s t bs pl rows n bo arr tx log builder hp stop G H E A Span B T D By (fun a _=>W a)). Qed.
Lemma table_heap_frame_exit {F}(s t u:state 64 F)hp stop:
state_frame u=state_frame t ->table_heap_frame s t hp stop ->table_heap_frame s u hp stop.
Proof.
intros Eq [Ptr Stop Al Span B T Dom Byte Words].
assert(G:globals u=globals t)by exact(f_equal (@globals _ _)Eq).
assert(M:memory u=memory t)by exact(f_equal (@memory _ _)Eq).
assert(D:memaddrs u=memaddrs t)by exact(f_equal (@memaddrs _ _)Eq).
assert(E:be u=be t)by exact(f_equal (@be _ _)Eq).
constructor;unfold heap_ptr_at in *;rewrite ?G,?D,?E;try assumption.
intros a Below;rewrite M;exact(Words a Below).
Qed.
End Qbk.

Module Qbh.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Import Qam QaH Qeh Qjm.
Lemma reusable_table_contents_segments {F}(s:state 64 F) hp tab size stride a:
reusable_table_contents s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,array_segments tab stride a b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(Min & Ak & An & Ao & End & (pos & next & live & slots & Layout & _))Low Str.
destruct Layout as((F0 & N0 & O0) & K0 & K1 & _).
change(2701131776<=w2n tab)in Low;intros b n [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity in *;repeat split;nia.
Qed.
Lemma runtime_group_data_frame {F}(s t:state 64 F) hp stop owns rows:
reusable_instance_group s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
reusable_instance_group t stop owns rows.
Proof.
intros(Items & Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp stop _ _ _ (table_lanes r)_ Rep Grow Width eq_refl Dom Byte (fun b n a=>W r b n a In)).
Qed.
Lemma runtime_message_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;lia.
Qed.

Import Qbk.
Lemma runtime_heap_frame {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G [H E A Span B T D By W];exact(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
End Qbh.

Module Qia.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Definition instance_cell r a:=exists b n,instance_segments r b n /\contained_word b n a.
Lemma journal_instance_cell {F}(s:state 64 F)r hp a:
let tab:=table_address r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=array_capacity arr in
reusable_instance_ready s hp r ->journal_cell tab ns ord cap a ->instance_cell r a.
Proof.
intros tab arr ns ord cap (_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _).
change(insertion_table_layout s tab(array_keys arr)ns ord pos(table_bytes r)(table_stride r)cap)in Layout.
destruct Layout as((Floor & NR & OR) & KF & KN & _).
intros[(off & Off & ->)|[(i & off & B & Off & ->)|(i & B & ->)]].
- exists tab,88;split;[left;auto|unfold contained_word;destruct Off as[->|[->| ->]];rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia].
- exists ns,((cap+1)*32);split;[right;right;left;auto|unfold contained_word].
assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) B ltac:(lia)),Of;lia.
- exists ord,((cap+1)*8);split;[right;right;right;auto|unfold contained_word;rewrite(order_slot_unsigned ord i cap OR B);lia].
Qed.
Theorem returning_delete_footprint {F}(s t:state 64 F)r hp root pos live tag ret:
let tab:=table_address r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=array_capacity arr in
reusable_instance_ready s hp r ->indexed_rollback_table s tab ns ord root(n2w(table_bytes r))pos cap live tag ->0<w2n pos ->
code s=guest_table ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
writes_within(instance_cell r)(memory s)(memory t).
Proof.
intros tab arr ns ord cap Ready Index Pos Code T Run a Outside.
destruct(classical_dec(ret=ValWord(n2w 1)))as[->|Miss].
- change(holds(word_points_to a(memory s a))(memory t)).
apply(indexed_guest_delete_frame s t tab ns ord root(n2w(table_bytes r))pos cap live tag _ Index Pos Code T Run);[|reflexivity].
intros x Eq J;change(x=a)in Eq;subst x;apply Outside;exact(journal_instance_cell s r hp a Ready J).
- pose proof(unsuccessful_deletion_preserves_frame s t ret Code Run Miss)as E;rewrite(f_equal (@memory 64 F)E:memory t=memory s);reflexivity.
Qed.
Import QaBn Qcg QCq.
Theorem runtime_delete_writes {F}(s t:state 64 F)r hp ret:
reusable_instance_ready s hp r ->code s=guest_table ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
writes_within(instance_cell r)(memory s)(memory t).
Proof.
intros Ready Code T Run;pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & _ & _ & _ & _ & _ & _ & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Index & _)].
- pose proof(empty_delete_returns_zero s t _ ret Code T Empty Run)as ->.
pose proof(unsuccessful_deletion_preserves_frame s t _ Code Run ltac:(discriminate))as Eq.
intros a _;rewrite(f_equal (@memory 64 F)Eq:memory t=memory s);reflexivity.
- exact(returning_delete_footprint s t r hp root pos live tag ret Ready Index Pos Code T Run).
Qed.
End Qia.

Module QuG.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import Qia QaH Qbh Qjm Qeh QaG.
Lemma apart_cell r b n a:
apart_from(fun c k=>c=b /\k=n)r ->contained_word b n a ->~instance_cell r a.
Proof. intros Sep [Lo Hi](c & k & Seg & L & H);destruct(Sep b n c k(conj eq_refl eq_refl)Seg);lia. Qed.
Theorem runtime_mutated_member {F}(s t:state 64 F)hp owns prefix r suffix:
let members:=prefix++r::suffix in
reusable_instance_group s hp owns members ->List.NoDup(map table_address members) ->
memaddrs t=memaddrs s ->be t=be s ->writes_within(instance_cell r)(memory s)(memory t) ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r) ->
reusable_instance_group t hp owns members /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros members(Items & Pairs) Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:table_address r<>table_address q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address prefix)(map table_address suffix)(table_address r) Unique);rewrite <-map_app,Eq;apply in_map;exact InRest. }
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes q)_ Rep (N.le_refl _) Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Writes;apply(apart_cell r b n a);[|exact Cell].
intros c k d l [-> ->] S;exact(Pairs r q R Q Diff b n d l Seg S).
- intros b n a O Cell;apply Writes;apply(apart_cell r b n a);[|exact Cell].
intros c k d l [-> ->] S;exact(proj2(Items r R)b n d l O S).
Qed.
End QuG.

Module Qg0.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qrj.
Import Qaw Qbn.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[account_index_table]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import Qco.
Theorem owned_message_record_set {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsR TxR MsgR (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists (old++fresh)warm _ Same)as(both & warm' & NewList & BothSame & WarmSame).
destruct(split_bound_lists old fresh _ BothSame)as(old' & fresh' & MidList & OldSame & TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(same_field_bindings t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r [<-|[<-|[]]];vm_compute;discriminate.
* rewrite <-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qg0.

Module Qi4.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qrj.
Import Qaw Qbn.
Import Qco.
Import QkN Qjm QuG Qia QaH Qbh Qeh Qb5 Qg0 Qn8 ProtectedGlobal Qah.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Theorem runtime_message_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s(owner_record o bs tx msg)row r ->reusable_instance_ready s hp r ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & r & post & ListEq & Bind);pose proof Bind as((_ & Field) & Size & Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:has_word s(strlit "t")(table_address r))by(congruence).
pose proof(runtime_delete_writes s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M) Run Miss)as Eq.
destruct Ready as(Base & Width & Wide & Rep);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _) Width eq_refl Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal (@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(runtime_mutated_member s t hp owns pre r post Group Unique Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Writes Contents)as(Kept & W).
split;[|split;[exact W|intros a High;apply Writes;intros(b & len & Seg & Lo & Hi);destruct Ready as(Base & Width & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & End);lia]];rewrite <-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr") ret ltac:(cbn;auto)(proj1 M) Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t (strlit "bs") ret ltac:(cbn;auto)(proj1 M) Run);exact Bs|split;[rewrite(delete_global_read s t (strlit "ts") ret ltac:(cbn;auto)(proj1 M) Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* exact(conj Kept(conj Unique Bounds)).
Qed.
End Qi4.

Module QiH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Definition mark_safe_slots:list N:=[0;64;104;184].
Definition mark_slot_helpers:=List.map strlit ["charge_gas";"pc_add";"op_stop";"op_jumpdest"].
Example mark_slot_programs:
forallb(slot_routine(member_name mark_slot_helpers)mark_safe_slots)mark_slot_helpers=true /\
forallb(preserves_key(strlit "ev")5)mark_slot_helpers=true.
Proof. vm_compute;auto. Qed.
Definition slot_dispatch_check op:=
match dispatch_route op dispatcher with
|Some(_,Some p)=>frame_writes(member_name mark_slot_helpers)mark_safe_slots p && checked_writes p
|_=>false end.


Local Opaque dispatcher evaluate guest_table.



Import Qpb QcY.
End QiH.

Module Qti.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qhj.
Lemma message_stores_within_record {F}(s t:state 64 F) m parent gas bank ret:
has_word s (strlit "m") m -> has_word s (strlit "pm") parent -> message_arguments s gas bank ->
evaluate(message_program,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall off,off<176 ->addr<>(m+n2w off)%w) ->memory t addr=memory s addr.
Proof.
intros M P (Sc & G & B & (a & b & c & d & Quad) & tr & st & dis & Tr & St & Dis).
rewrite checked_message_program;intro E.
destruct (written_fields_return first_fields _ _ _ _ _ M Sc first_types E) as (v & Lv & Fv & T).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Lv;exact M).
assert (Gv:has_word v (strlit "gas") gas) by (unfold has_word;rewrite Lv;exact G).
destruct (return_after_store _ _ _ _ _ _ T) as (w & Put & T1).
destruct (local_store_frame _ _ _ _ _ 40 Mv Gv Put) as (Lw & Gas & Fw).
assert (Mw:has_word w (strlit "m") m) by (unfold has_word;rewrite Lw;exact Mv).
assert (Bw:has_word w (strlit "reservoir") bank) by (unfold has_word;rewrite Lw,Lv;exact B).
destruct (return_after_store _ _ _ _ _ _ T1) as (x & Put1 & T2).
destruct (local_store_frame _ _ _ _ _ 48 Mw Bw Put1) as (Lx & Bank & Fx).
assert (Mx:has_word x (strlit "m") m) by (unfold has_word;rewrite Lx;exact Mw).
assert (Qx:FLOOKUP (locals x)(strlit "value")=Some(quad a b c d)) by (rewrite Lx,Lw,Lv;exact Quad).
destruct (return_after_store _ _ _ _ _ _ T2) as (y & Put2 & T3).
pose proof (message_quad_frame x y m a b c d Mx Qx Put2) as Fy.
destruct (store_keeps_bindings _ _ _ _ Put2) as (Ly & _).
assert (My:has_word y (strlit "m") m) by (unfold has_word;rewrite Ly;exact Mx).
assert (LS:locals y=locals s) by congruence.
assert (Sy:scalar_inputs y) by (unfold scalar_inputs,has_word;rewrite LS;exact Sc).
destruct (written_fields_return payload_fields _ _ _ _ _ My Sy payload_types T3) as (z & Lz & Fz & T4).
assert (L:locals z=locals s) by congruence.
destruct (depth_program_return z t m parent tr st dis ret) as (actual & Read & -> & Depth & Ft);
try solve [unfold has_word;rewrite L;assumption];try exact T4.
intros addr Safe;rewrite Ft,Fz,Fy,Fx,Fw,Fv;try reflexivity;try(apply Safe;lia).
all:intros off In;apply Safe;cbn [first_fields payload_fields List.map fst List.In] in In;intuition lia.
Qed.
Theorem constructed_child_message_footprint {F}(s t:state 64 F) fp sp gas bank ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
message_arguments s gas bank ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,w2n fp<=w2n m /\w2n m+176<=w2n sp /\
forall a,outside_allocation m 176 a ->memory t a=memory s a.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(pv & last & Read & Body & ->).
change(eval s(gas_load(strlit "ev")112)=Some pv) in Read.
destruct(read_one_scalar _ _ _ Read) as([parent] & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert (Fn:FLOOKUP guest_table (strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set (alloc:=st) in New end.
destruct (new_message_block alloc u fp sp val C Sp Fp Ordered New) as (m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set (entry:=st) in Fields end.
assert (Ptrs:has_word entry (strlit "m") m /\ has_word entry (strlit "pm") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as (M & P).
exists m;split;[exact Low|split;[exact Room|intros addr Out]].
assert(Apart:forall off,off<176 ->addr<>(m+n2w off)%w).
{ intros off Hi Eq;unfold outside_allocation in Out;subst addr;rewrite frame_slot_offset in Out by(pose proof(w2n_lt sp);lia);lia. }
change(memory z addr=memory s addr);rewrite(message_stores_within_record entry z m parent gas bank ret M P
(constructor_arguments s u parent m gas bank Args) Fields addr Apart).
exact(Clean addr Out).
Qed.
Import Qk3 Qbz.
End Qti.

Module Qqg.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qhj.
Import QhF Qti Qbz Qk3.
Definition child_formals:list(varname*shape):=[(strlit "caller",One);(strlit "target",One);(strlit "current_target",One);(strlit "gas",One);(strlit "reservoir",One);(strlit "value",Comb[One;One;One;One]);(strlit "data",One);(strlit "data_n",One);(strlit "code_address",One);(strlit "code",One);(strlit "code_n",One);(strlit "transfer",One);(strlit "is_static",One);(strlit "disable_pre",One)].
Example child_message_lookup:FLOOKUP guest_table(strlit "child_message")=Some(child_formals,(function_body guestFn_child_message,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma child_entry_arguments {F}(s:state 64 F) vs p ls rt:
lookup_code guest_table(strlit "child_message") vs=Some(p,(ls,rt)) ->
p=function_body guestFn_child_message /\exists gas bank,message_arguments (set_locals ls s) gas bank.
Proof.
unfold lookup_code;rewrite child_message_lookup;destruct(_ && _)%bool eqn:T;[|discriminate].
apply Bool.andb_true_iff in T as(_ & Types);apply bool_decide_spec in Types;unfold child_formals in Types.
inversion Types as[|? scaller ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? starget ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? scurrent ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? sgas ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? sbank ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? svalue ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? sdata ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? slen ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? saddress ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? scode ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? scodelen ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? stransfer ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? sstatic ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? sdisable ? ? ty13 tail13];subst;clear tail12.
inversion tail13;subst.
intros [= <- <- <-];split;[reflexivity|].
destruct scaller as[[w0]| |];try discriminate ty0.
destruct starget as[[w1]| |];try discriminate ty1.
destruct scurrent as[[w2]| |];try discriminate ty2.
destruct sgas as[[w3]| |];try discriminate ty3.
destruct sbank as[[w4]| |];try discriminate ty4.
destruct(shape_is_quad svalue (eq_sym ty5)) as(a & b & c & d & ->).
destruct sdata as[[w6]| |];try discriminate ty6.
destruct slen as[[w7]| |];try discriminate ty7.
destruct saddress as[[w8]| |];try discriminate ty8.
destruct scode as[[w9]| |];try discriminate ty9.
destruct scodelen as[[w10]| |];try discriminate ty10.
destruct stransfer as[[w11]| |];try discriminate ty11.
destruct sstatic as[[w12]| |];try discriminate ty12.
destruct sdisable as[[w13]| |];try discriminate ty13.
exists w3,w4;split.
- intros k In;cbn [scalar_args List.map List.In] in In;repeat destruct In as[<-|In];try contradiction;eexists;reflexivity.
- split;[reflexivity|split;[reflexivity|split;[exists a,b,c,d|exists w11,w12,w13;repeat split];reflexivity]].
Qed.
End Qqg.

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
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qhl QeO.
Lemma allocated_message_globals {F}(s t:state 64 F) fp sp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(function_body guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & sh & value & u & v & A & L & Alloc & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 176) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S & F0 & Above & Room & -> & Mem & Globals).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in S;rewrite Sp in S;injection S as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set (m:=scratch_base (n2w 176) sp) in *;specialize (Room Ordered);change (w2n m+176<=w2n sp) in Room.
assert (Al:aligned 3 m=true) by (unfold m,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (M:has_word entry (strlit "m") m) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Body) as (vs & p & lc & rt & rv & z & Args & Look & Clear & End).
cbn [extra.OPT_MMAP eval] in Args;rewrite M in Args;injection Args as <-.
destruct (clear_branch_call entry z m _ _ _ _ (eq_trans Cu C) Look Al ltac:(pose proof (w2n_lt sp);lia) Clear) as (Restored & Clean).
pose proof (returned_expression _ _ _ _ End) as V;change (FLOOKUP (locals entry) (strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst v;exists m;split;[reflexivity|split;[exact Above|split;[exact Room|]]].
change(globals z=globals s |+ (strlit "scratch_ptr",ValWord m));rewrite Restored;exact Globals.
Qed.
Example child_field_effects:
globals_check(fun _=>false)message_program=true /\checked_return 48 (strlit "m") message_program=true.
Proof. vm_compute;auto. Qed.
Theorem child_message_globals {F}(s t:state 64 F) fp sp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(pv & last & Read & Body & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert(Fn:FLOOKUP guest_table(strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st) in New end.
destruct(allocated_message_globals alloc u fp sp val C Sp Fp Ordered New) as(m & -> & Low & Room & G).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st) in Fields end.
assert(M:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 48 _ _ (proj2 child_field_effects) entry z _ m M Fields) as Ret.
assert(Code:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ New) C)).
pose proof(globals_check_sound (fun _=>false) ltac:(intros f H;discriminate H) message_program (proj1 child_field_effects) entry z _ Code Fields) as Stable.
exists m;split;[exact Ret|split;[exact Low|split;[exact Room|]]].
change(globals z=globals s |+ (strlit "scratch_ptr",ValWord m));rewrite Stable;exact G.
Qed.
End QlS.

Module Qte.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=QrZ.child_binding begin_generic.
Example child_binding_cut:prefix_target child_msg_mark [] (snd depth_parts)=Some child_msg_site.
Proof. reflexivity. Qed.
Definition mark_readers:=grant(strlit "scratch_mark")(grant(strlit "frame_mem_mark")no_reads).
Lemma mark_readers_sound {F}:@read_env F mark_readers.
Proof.
apply grant_sound;[apply grant_sound;[apply no_reads_sound|]|].
- apply(read_only_entry no_reads _ [] (function_body guestFn_frame_mem_mark) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity].
- apply(read_only_entry no_reads _ [] (function_body guestFn_scratch_mark) One);[vm_compute;reflexivity|apply no_reads_sound|reflexivity].
Qed.
Example child_prefix_is_read_only:read_only mark_readers (before_mark child_msg_mark(snd depth_parts))=true.
Proof. vm_compute;reflexivity. Qed.
End Qte.

Module Qu5.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qhj.

Import Qti QaL QJ Qjr Qaf Qcs QbE QlB QaW QnW Qac ProtectedGlobal.
Definition handle_copy_tail:=match static_fields with Seq _ tail=>tail|_=>Skip end.
Definition handle_copy_mark(p:prog 64):=match p with Seq(Store a _) _=>
match fixed_offset(strlit "m")a with Some n=>n=?152|None=>false end|_=>false end.
Example handle_copy_path:prefix_target handle_copy_mark [strlit "m";strlit "disable_pre"] message_program=Some handle_copy_tail.
Proof. vm_compute;reflexivity. Qed.
Example child_ev_check:call_global_check (strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_child_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_parent_handle {F}(s t:state 64 F)m ev dst src:
has_word s(strlit "m")m ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(Store(message_slot dst)(gas_load(strlit "ev")src),s)=(None,t) ->
gas_cell t m dst=gas_cell s ev src /\(forall a,a<>(m+n2w dst)%w ->memory t a=memory s a).
Proof.
intros M Ev Run;destruct(stored_value _ _ _ _ Run)as(v & R).
destruct(table_field_loaded s _ _ _ R)as(h & tab & G & _ & C & ->);rewrite Ev in G;injection G as <-.
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ M) R Run)as(_ & Value & Other);rewrite C;auto.
Qed.
Lemma copied_parent_handles {F}(s t:state 64 F)m ev disable ret:
has_word s(strlit "m")m ->has_word s(strlit "disable_pre")disable ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall off,off=168 \/off=176 ->protected_field m (ev+n2w off)%w [152;160;168]) ->
evaluate(handle_copy_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\gas_cell t m 152=gas_cell t ev 168 /\gas_cell t m 160=gas_cell t ev 176.
Proof.
intros M D Ev Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & P & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & Q & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(z & W & End).
destruct(store_keeps_bindings _ _ _ _ P)as(L & G);destruct(store_keeps_bindings _ _ _ _ Q)as(L' & G').
destruct(copy_parent_handle s u m ev 152 168 M Ev P)as(A & K1).
destruct(copy_parent_handle u v m ev 160 176 ltac:(unfold has_word;rewrite L;exact M) ltac:(rewrite G;exact Ev) Q)as(B & K2).
destruct(local_store_frame v z m _ disable 168 ltac:(unfold has_word;rewrite L',L;exact M) ltac:(unfold has_word;rewrite L',L;exact D) W)as(Lz & _ & K3).
pose proof(returned_expression _ _ _ _ End)as R;change(FLOOKUP(locals z)(strlit "m")=Some ret)in R;rewrite Lz,L',L,M in R;injection R as <-.
apply return_local_state in End;subst t;split;[reflexivity|].
change(gas_cell z m 152=gas_cell z ev 168 /\ gas_cell z m 160=gas_cell z ev 176).
unfold gas_cell in *;split.
- rewrite K3,K2 by frame_offsets;rewrite A;rewrite K3,K2,K1 by(apply Sep;cbn;auto).
reflexivity.
- rewrite K3 by frame_offsets;rewrite B;rewrite K3,K2 by(apply Sep;cbn;auto);reflexivity.
Qed.

Theorem child_message_inherits_access {F}(s t:state 64 F) ev fp sp gas bank ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->message_arguments s gas bank ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\memaddrs s m /\ w2n fp<=w2n m /\w2n m+176<=w2n sp /\
gas_cell t m 152=gas_cell s ev 168 /\gas_cell t m 160=gas_cell s ev 176.
Proof.
intros C Ev Sp Fp Ordered ParentHi ParentRoom Args E;pose proof E as Whole.
pose proof(full_globals_sound (strlit "ev") _ (preserves_key_sound (strlit "ev") 8) _ child_ev_check s t _ C Whole)as EndEv.
destruct(constructed_child_message_footprint s t fp sp gas bank ret C Sp Fp Ordered Args Whole)as(other & _ & Bound & Outside).
assert(Parent:forall off,off<280 ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply Outside;right;rewrite frame_slot_offset by lia;lia. }
destruct(returned_decl _ _ _ _ _ _ _ E) as(pv & last & Read & Body & ->).
change(eval s(gas_load(strlit "ev")112)=Some pv) in Read.
destruct(read_one_scalar _ _ _ Read) as([parent] & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert (Fn:FLOOKUP guest_table (strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set (alloc:=st) in New end.
destruct (new_message_block alloc u fp sp val C Sp Fp Ordered New) as (m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set (entry:=st) in Fields end.
assert (Ptrs:has_word entry (strlit "m") m /\ has_word entry (strlit "pm") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as (M & P).

change(evaluate(message_program,entry)=(Some(panSem.Return ret),z))in Fields.
destruct(checked_prefix_path _ _ _ _ handle_copy_path _ _ _ _ _ (reached_root message_program entry) Fields)
as(copy & lastCopy & Path & At & Slots & BodyCopy).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ BodyCopy)as(end_ & End & Data);rewrite Fields in End;injection End as <-.
assert(Mc:has_word copy(strlit "m")m)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact M).
destruct(constructor_arguments s u parent m gas bank Args)as(_ & _ & _ & _ & tr & st & dis & _ & _ & Dis).
assert(Dc:has_word copy(strlit "disable_pre")dis)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact Dis).
assert(CopyG:globals z=globals lastCopy)by exact(f_equal (@globals 64 _) Data).
assert(CopyM:memory z=memory lastCopy)by exact(f_equal (@memory 64 _) Data).
assert(Ce:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) C).
assert(Gc:FLOOKUP(globals copy)(strlit "ev")=Some(ValWord ev)).
{ rewrite <-Ev,<-EndEv;change(FLOOKUP(globals copy)(strlit "ev")=FLOOKUP(globals z)(strlit "ev"));rewrite CopyG.
symmetry;exact(full_key_kept (strlit "ev") handle_copy_tail eq_refl copy lastCopy _ (path_code _ _ Ce _ _ At) BodyCopy). }
destruct(copied_parent_handles copy lastCopy m ev dis ret Mc Dc Gc ltac:(
intros off O j J Eq;apply(f_equal w2n)in Eq;assert(j<=168)by(cbn in J;intuition lia);
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt sp);lia);lia) BodyCopy)as(Ret & First & Second).
assert(Dom:memaddrs s m).
{ destruct(return_after_store _ _ _ _ _ _ Fields)as(a & Put & _).
destruct(stored_value _ _ _ _ Put)as(x & X).
destruct(read_one_scalar _ _ _ X)as([n] & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval entry _ _ (n2w 0) M) X Put)as(Valid & _).
rewrite(proj1 WORD_ADD_0)in Valid;change(memaddrs u m)in Valid;rewrite(proj1(evaluate_invariants _ _ _ _ New))in Valid;exact Valid. }
exists m;split;[exact Ret|split;[exact Dom|split;[exact Low|split;[exact Room|]]]].
split.
- rewrite <-(Parent 168 ltac:(lia));change(gas_cell z m 152=gas_cell z ev 168);unfold gas_cell;rewrite CopyM;exact First.
- rewrite <-(Parent 176 ltac:(lia));change(gas_cell z m 160=gas_cell z ev 176);unfold gas_cell;rewrite CopyM;exact Second.
Qed.
End Qu5.

Module Qvn.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=QrZ.child_binding begin_generic.
Example child_binding_cut:prefix_target child_msg_mark [] (snd depth_parts)=Some child_msg_site.
Proof. reflexivity. Qed.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.



Import QtV.
End Qvn.

Module Qako.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QzT QT9 QdR Qfv QQ QaL QJ Qac Qjr Qaq Qaj QbS QG Qab QaG QbE Qak QlB.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _) _ =>match fixed_offset(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark [strlit "msg"](function_body guestFn_frame_new)=Some after_table_store.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QzT QT9 QdR Qfv QQ QaL QJ Qac Qjr Qaq Qaj QbS QG Qab QaG QbE Qak QlB.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import Qv1 Qhe Qk3 Qdk Qat QaU QgW Qkk QJC QZ Qaq QgV Qay QaI QhC QaC Qbp Qa8 QQM QaB.
Import Q5b QbM Qaf Qd7 Qdf QcN QY QbW QbS Qc6.
Local Transparent guest_table.
Import Qcwm QdR Qv1 QvR.
Theorem heap_message_snapshots input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(function_body guestFn_frame_new)s ->
has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child /\copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start At Msg Pointers Arenas Older Room Run FitCode Tables.
pose proof Pointers as(_ & Fp & Sp);pose proof Arenas as(_ & _ & Floor & Order & Upper & _).
destruct(installed_frame_new_snapshots input ctxt s0 k s t msg ret D At Msg Run)
as(u & e & Site & R & _ & _ & Suffix & Publish).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=guest_table)by exact(path_code _ _ C _ _ At).
destruct(frame_new_record s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child & R' & (Low & Fit & _) & Gap);rewrite R in R';injection R' as <-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ s (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
assert(Old:w2n msg+176<=w2n fp)by lia.
pose proof(frame_new_preserves_heap s t msg fp sp _ _ _ ret (path_mapped _ _ _ _ Map At) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Arenas)))) Empty Msg Fp Sp Order (or_introl Old) Room
(load_cell_word s msg 120) FitCode (load_cell_word s msg 40)(load_cell_word s msg 48) Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate || reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n(msg+n2w i)%w<w2n e)by(intros i I;rewrite frame_slot_offset by lia;lia).
assert(Stable:forall i,i<=160 ->load_table(memory u)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite <-(Suffix _ (outside_child_record e (msg+n2w i)%w ltac:(lia) (or_introl (MsgAbove i I)))).
rewrite Preserved by(rewrite frame_slot_offset by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->outside_snapshot e(msg+n2w i)%w /\outside_snapshot e(load_table(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply outside_child_record;try lia.
- left;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite frame_slot_offset by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_ & Handles & Pair);split;[unfold copied_access_handles in *;destruct Handles as(A & B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
Theorem heap_opened_snapshots input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D Site ltac:(cbn;auto))as(parent & Ev).
assert(Prev:continuation_word s)by exact(installed_frame_words input ctxt s0 k _ _ _ (strlit "cur_cont") D Site ltac:(cbn;auto)).
destruct(frame_open_link s t parent kind msg ret Ev Prev Kind Msg Run)as(active & record & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
assert(Tick:=returning_binding_consumes_clock _ _ _ _ _ _ _ _ Body).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Look & New & Tail & ->).
assert(Arg:vs=[ValWord msg])by(cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity).
subst vs.
assert(NewSite:reached QG.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists [ValWord msg];split;[exact Args|split;[exact Look|cbn [set_var set_locals clock]in *;lia]]. }
assert(Fn:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(heap_message_snapshots input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e & -> & Handles & A & B).
destruct(frame_new_cells_and_order entry u _ Ms New)as(e' & [= <-] & Arena & Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:has_word v(strlit "child")e)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=returns_binding_sound _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as <-.
assert(Cv:code v=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:guest_arenas v)by exact(frame_new_keeps_arenas entry u _ Ms (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered)))) New Logic.I).
assert(Pv:continuation_word v)by exact(continuation_word_preserved _ entry u _ Prev New).
assert(P:has_word v(strlit "parent")parent /\has_word v(strlit "kind")kind /\has_word v(strlit "msg")msg)
by(unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P & K & M).
destruct(continuation_record_writes v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec & Cur & Gap & Keep).
destruct(frame_open_tail_record_floor v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' & Cur' & Floor);rewrite Cur in Cur';injection Cur' as <-.
destruct Handles as(Addr & Stor).
change(load_table(memory v)e 168=load_table(memory s)msg 152)in Addr.
change(load_table(memory v)e 176=load_table(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(record_frames_snapshot v z e rec _ 168 264 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_introl eq_refl)) Addr A Dom Keep)as(Addr' & A').
destruct(record_frames_snapshot v z e rec _ 176 272 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_intror eq_refl)) Stor B Dom Keep)as(Stor' & B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.
End Qako.

Module Qxo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QzT QT9 QdR Qfv QQ QaL QJ Qac Qjr Qaq Qaj QbS QG Qab QaG QbE Qak QlB.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _) _ =>match fixed_offset(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark [strlit "msg"](function_body guestFn_frame_new)=Some after_table_store.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QzT QT9 QdR Qfv QQ QaL QJ Qac Qjr Qaq Qaj QbS QG Qab QaG QbE Qak QlB.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import Qv1 Qhe Qk3 Qdk Qat QaU QgW Qkk QJC QZ Qaq QgV Qay QaI QhC QaC Qbp Qa8 QQM QaB.
Import Q5b QbM Qaf Qd7 Qdf QcN QY QbW QbS Qc6.
Local Transparent guest_table.
Import Qcwm QdR Qv1 QvR.
Import Qad Qi7 Qako QvN Qwt Qa89 QYi QQm QjE Qjl Qca.
End Qxo.

Module Qbg.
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
Import QaF QaN QT QN Qqs Qg1 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhI Qc7 Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qlm Qqg QrZ QaL Qbu Qb6 Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo QlS Qao.
Import Qte.
Import alignment.
Import Qu5 QvR Qv1 Qaf Qab Qaa Qay QbE QdR Qfv Qak QZ Qhe Qjl QbM Qqg QG QbS QJ.
Import SourceSemantics Parameters.
Import Qvn Qti.
Import QtV Qxo Qwt QvN Qad Qca.
Lemma reached_byte_order {F} root (s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intro R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) end.
Qed.
End Qbg.

Module Qfy.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import Qi1 Qa9.
Lemma active_key_region bs pl rows n bo arr tx log builder:
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx (block_key_address bs) 64.
Proof. left;right;right;right;left;left;left;split;reflexivity. Qed.
Lemma active_storage_key_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
let buf:=block_key_address bs in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf) 52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros buf (hp & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Lo End Gl Dom Byte W.
exists hp,old,fresh;split;[unfold heap_ptr_at;rewrite Gl;exact Ptr|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L E];apply W;left;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L E];apply W;right;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|exact Bounds]].
apply(group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len (active_key_region bs pl rows n bo arr tx log builder) Sg).
unfold segment_apart in Away;apply W;lia.
Qed.
End Qfy.

Module QoA.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qj3.
Lemma mark_active_block_read {F}(s t:state 64 F) bs pl rows n bo arr tx log builder addr ret:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(active_record_set en fin bs pl rows n bo arr tx log builder true row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+20<=dimword 64);lia) (preblock_query_covered bs pl rows n log bo arr builder tx addr 20 Low High Fit) Body)as(Done & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End QoA.

Module QamG.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qrj.
Import Qaw Qbn.
Import QbLm Qm2 QRK Qe8 Qcg Qar QaX Qco Qg0.
Lemma ready_instance_bounded {F}(s:state 64 F)hp r:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->instance_ready s hp r ->bounded_setter_table s(table_address r).
Proof.
intros H Hi R;destruct R as(Base & Width & Str & Shape).
pose proof(proj2(table_contents_segments _ _ _ _ _ _ Shape Base Str (table_address r)88 ltac:(left;auto)))as Fit.
destruct Shape as(Min & Ak & An & Ao & End & [(Lay & Head & Nil)|(pos & next & Ready & Range & Count)]).
- exists hp,hp,(table_bytes r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|left]]]]].
eexists _,_,_,_;split;[exact Lay|split;[exact Head|split;[exact Nil|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n False;contradiction.
- exists hp,hp,(table_bytes r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|right]]]]].
eexists _,_,_,_,pos,next;exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End))))))).
Qed.
Lemma bounded_setter_word {F}(s t:state 64 F)tab key value rv:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
bounded_setter_table s tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M T K V (hp & limit & size & stride & H & Fit & Floor & Hi & W & Shape) E a High.
destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _)|(ks & ns & ord & half & pos & next & R & Range & Count & Min & _)].
- apply(empty_setter_outside s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay E);right;lia.
- exact(public_set_high_cell s t tab hp ks ns ord pos size stride (2*half) next _ key rv R (proj1 Range)(proj2 Range) ltac:(lia) ltac:(lia) H ltac:(lia) Hi M T V K W E a High).
Qed.
Lemma owned_message_row_bound {F}(s:state 64 F)bs tx msg fence first owns o row tab:
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->bounded_setter_table s tab.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) In Slot.
assert(Sel:exists item,List.In item((old++fresh)++warm) /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in In;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;left;apply in_or_app;left;apply in_elt|exact B].
- destruct(row_binding_member _ _ _ _ _ Tx In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;left;apply in_or_app;right;apply in_elt|exact B].
- destruct(row_binding_member _ _ _ _ _ Warm In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;right;apply in_elt|exact B]. }
destruct Sel as(item & I & ((_ & Field) & _));rewrite Slot in Field;injection Field as ->.
exact(ready_instance_bounded s hp item H Limit (proj1(proj1 Group item I))).
Qed.
End QamG.

Module QyR.
Import Qj3.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import QbN Qfl Qb8.
Import Qhn.
Import Qaw Qg0 Qbe.
Import QoA.
Import Qco.
Import QamG.
Definition framed_table_word(owns:word 64->N->Prop)(a:word 64):=(exists b len,owns b len /\contained_word b len a) \/w2n heap_limit<=w2n a.
Lemma owned_mark_message_transaction_words {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) row key name:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
List.In row tx_rows ->has_word s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(mark_read_call (record_offset row) name,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Query Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(owned_message_record_set en fin bs tx msg fence first owns transaction_fields row (table_address item)key(n2w 1) rv ltac:(apply Cover;left;left;left;auto) ltac:(apply Cover;left;right;auto) ltac:(apply Cover;right;auto) Ge Member Se Me T K V Fit Query Body)as(Done & Words).
pose proof(owned_message_row_bound en bs tx msg fence first owns transaction_fields row (table_address item) Ge Member Se)as Live.
pose proof(bounded_setter_word en fin (table_address item) key (n2w 1) rv Me T K V Live Body)as High.
split;[change(message_tables_owning(state_frame t) bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;destruct Obs as[(b & len & O & C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma owned_mark_message_transaction {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) row key name:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
List.In row tx_rows ->has_word s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(mark_read_call (record_offset row) name,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Q R;destruct(owned_mark_message_transaction_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G Member Key Fit Q R)as(Keep & Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.


Lemma owned_mark_message_block_read_words {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) addr ret:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a) ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M G Fit Query Addr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(owned_message_record_set en fin bs tx msg fence first owns block_fields row (table_address item)addr(n2w 1) rv ltac:(apply Cover;left;left;left;auto) ltac:(apply Cover;left;right;auto) ltac:(apply Cover;right;auto) Ge Member Se Me T K V Fit Query Body)as(Done & Words).
pose proof(owned_message_row_bound en bs tx msg fence first owns block_fields row (table_address item) Ge Member Se)as Live.
pose proof(bounded_setter_word en fin (table_address item) addr (n2w 1) rv Me T K V Live Body)as High.
split;[change(message_tables_owning(state_frame t) bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;destruct Obs as[(b & len & O & C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma owned_mark_message_block_read {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) addr ret:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a) ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Fit Q Key R;destruct(owned_mark_message_block_read_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover addr ret M G Fit Q Key R)as(Keep & Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.
End QyR.

Module Q12.
Import Qam.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Import Qco.
Lemma owned_message_region_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) hp stop buf size protected len:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->owns protected len ->w2n protected<=w2n buf ->w2n buf+size<=w2n protected+len ->
segment_apart buf size bs 80 ->segment_apart buf size tx 72 ->segment_apart buf size msg 176 ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+size<=w2n a) ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Owned Begin End Ab At Am Keep.
assert(BsLo:88<=w2n bs)by(exact(proj1(Bounds bs 80 (Cover _ _ (or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
unfold segment_apart in Ab,At,Am.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b l O;specialize(Bounds b l O);lia]].
apply(group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len0 a I Seg [Low E].
destruct(proj1 Gr r I)as(Ready & Apart);pose proof(instance_span s hp r b len0 Ready Seg)as(Slo & Shi).
specialize(Apart protected len b len0 Owned Seg);unfold segment_apart in Apart.
destruct Ready as(Rlo & _);unfold sourceBase in Rlo;apply Keep;lia.
Qed.
End Q12.

Module Qa6.
Import Qa9 Qbe.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qfy Qaz.
Import alignment.
Import Qaw QyR Q12 QuC.
Definition storage_key_order(bs tx:word 64):=w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n tx.
Import Qco.
Lemma owned_message_storage_key_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
let buf:=block_key_address bs in message_tables_owning s bs tx msg fence first owns ->storage_key_order bs tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros buf G (Lo & High) Gl Dom Byte W;pose proof G as(hp & old & fresh & warm & H & Al & Hi & Bf & Tf & Mf & _).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
change(w2n bs+80<=w2n buf)in Lo;change(w2n buf+64<=w2n tx)in High.
refine(owned_message_region_frame s t bs pl rows n bo arr tx log builder msg fence first owns Cover hp hp buf 52 buf 64 G H Ht Al (conj (N.le_refl _) Hi) (f_equal (fun g=>FLOOKUP g(strlit "bs")) Gl) (f_equal (fun g=>FLOOKUP g(strlit "ts")) Gl) Dom Byte _ (N.le_refl _) _ _ _ _ _).
- apply Cover;left;apply active_key_region.
- lia.
- right;exact Lo.
- left;lia.
- left;lia.
- intros a _ _;exact(W a).
Qed.


Lemma owned_message_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
message_tables_owning s bs tx msg fence first owns ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros G Data Dom Byte;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(owned_message_tables_frame s t bs tx msg fence first owns hp hp);try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.


Lemma owned_mark_message_code_key_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
mapped s ->message_tables_owning s bs tx msg fence first owns ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M G addr Fit Key Run;set(row:=Build_record_table 40 52 56 8).
refine(owned_mark_message_transaction_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover row addr "k" M G ltac:(unfold row,tx_rows;cbn[List.In];tauto) Key ltac:(change(w2n addr+52<=dimword 64);lia) _ Run).
intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
End Qa6.

Module Qel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import Qbl Qag Qce QeR Qbt QyL QbC Qa4 Qbg Qa6 Qan Qab Qaf.
Definition writes_or_reads allow f:=arithmetic_reader 5 f || allow f.
Definition checked_effects allow:=invariant_check (arithmetic_read_only(arithmetic_reader 5))(writes_or_reads allow).
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma checked_effects_sound p:checked_effects allow p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(invariant_check_sound root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(Same x t);[exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Pass x t r (path_code _ _ (proj1 mapped_start) _ _ At) E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look (set_locals ls(dec_clock x)) t r (proj1 Mx) E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qel.

Module QJh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import Qbl Qag Qce QeR Qbt QyL QbC Qa4 Qbg Qa6 Qan Qab Qaf.
Import Qel.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis leaf_sound:forall p,leaf p=true ->preserves_phrase root start P p.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma checked_leaf_effects p:invariant_check leaf (writes_or_reads allow) p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(invariant_check_sound root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;split;[exact(leaf_sound q Pass x r t At Px E Flow)|].
destruct(Run q x r t At E)as(D & B);auto.
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look (set_locals ls(dec_clock x)) t r (proj1 Mx) E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QJh.

Module Qvg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaL Qcz QV4 QN QT Qd2 QaR QQ Qpb Qet Qdd Qag QG Qaf Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition snapshot_matches {F}(s:state 64 F):=FLOOKUP(locals s)(strlit "prep_snapshot")=FLOOKUP(globals s)(strlit "journal_n").
Lemma preparation_snapshot_catch {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s catch_prepare caller /\state_frame caller=state_frame s /\snapshot_matches caller /\
evaluate(catch_prepare,caller)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s prep_guard)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run prep_guard snapshot_arm panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s snapshot_arm s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & A & L & _ & Snap & R & E).
assert(M:memory t=memory last)by(eapply bind_tail_memory;[exact Run|exact A|exact L|exact Snap|exact E]).
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as <- <-|discriminate Snap].
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ R E)as(loaded & u & _ & R1 & B & Mu).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ R1 B)as(v1 & z & _ & R2 & H & Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[exact H|congruence]]]].
unfold snapshot_matches;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma prepare_snapshot_handler {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(catch_prepare,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,state_frame en=state_frame s /\ reached catch_prepare s depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
state_frame handler=state_frame failed /\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\ reached catch_prepare s prep_handler handler /\
evaluate(prep_handler,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold catch_prepare in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]depth_prepare ls rt)by(exists [];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(depth_prepare,en))as[[res|] failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End Qvg.

Module Qcwt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaL Qcz QV4 QN QT Qd2 QaR QQ Qpb Qet Qdd Qag QG Qaf Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qvg QfB QFa.
Lemma preparation_snapshot_frame {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s catch_prepare caller /\state_frame caller=state_frame s /\snapshot_matches caller /\FLOOKUP(locals caller)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\
evaluate(catch_prepare,caller)=(Some(panSem.Return ret),last) /\ state_frame t=state_frame last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s prep_guard)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run prep_guard snapshot_arm panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s snapshot_arm s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & A & L & _ & Snap & R & E & M).
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as <- <-|discriminate Snap].
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ R E)as(loaded & u & R1 & B & Mu).
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ R1 B)as(v1 & z & R2 & H & Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact H|congruence]]]]].
unfold snapshot_matches;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma prepare_snapshot_message_handler {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(catch_prepare,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,state_frame en=state_frame s /\ reached catch_prepare s depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
state_frame handler=state_frame failed /\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\ reached catch_prepare s prep_handler handler /\
evaluate(prep_handler,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold catch_prepare in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]depth_prepare ls rt)by(exists [];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(depth_prepare,en))as[[res|] failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]]].
Qed.
End Qcwt.

Module Qb2B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import Qbl Qag Qce QeR Qbt QyL QbC Qa4 Qbg Qa6 Qan Qab Qaf.
Import Qel.
Import QJh Qpj Qaj QiL Qcwt Qh0 QaC.
Definition journal_leaf(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.






Local Opaque guest_table guestAst evaluate.
End Qb2B.

Module QKB.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qrj.
Import Qaw Qbn.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[account_index_table]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import Qco.
Import Qb2B QamG Qg0 Qpj QaI Qn8 Qfl Qah ProtectedGlobal.
End QKB.

Module QK8.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i.
Import QsT QGM QbrY QfT.
Import QVr Qsy QJg Qaep.
Import QcN8.
Theorem recycled_leaf_parent {F} (s t:state 64 F) tab free successor next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride -> free<>n2w 0 -> valid_field s nodes free 0 successor -> w2n free<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
node_link t nodes free 0(n2w 0).
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 free (or_introl eq_refl)) as (Fd & Fv).
destruct(allocate_free_node_head entry z tab nodes free successor id (proj1 M) N Link eq_refl Fd Fv Nonzero Node) as (Gz & Changed).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node) as (-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab successor next cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap free LayoutP Ix) as Ready.
exact(constructed_leaf_parent pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail).
Qed.
End QK8.

Module QKO.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i.
Import QsT QGM QbrY QfT.
Theorem recycled_leaf_layout {F} (s t:state 64 F) tab free successor next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride -> free<>n2w 0 -> valid_field s nodes free 0 successor -> w2n free<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ globals t=globals s /\ node_header t tab successor next cap stride /\
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 free (or_introl eq_refl)) as (Fd & Fv).
destruct(allocate_free_node_head entry z tab nodes free successor id (proj1 M) N Link eq_refl Fd Fv Nonzero Node) as (Gz & Changed).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node) as (-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab successor next cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(finish_leaf_layout pre fin tab free successor next size stride keys nodes order pos cap value ret
Cp Tp (bind_same _ _ _) Vp HeadP LayoutP Ix P Tail) as (Id & Gl & Hf & Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End QKO.

Module QKC.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i.
Import QsT QGM QbrY QfT.
Import QVr Qsy QJg Qaep.
Theorem recycled_leaf_effect {F} (s t:state 64 F) tab free successor next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride -> free<>n2w 0 -> valid_field s nodes free 0 successor -> w2n free<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes free 24 (n2w(size*8)) /\ memory t(order_slot order pos)=Word free /\ node_link t nodes free 16 pos /\
(forall off w,off+8<=88 ->off<>24 ->off<>72 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w) /\
forall a,w2n nodes<=w2n a ->~internal_cells nodes free a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 free (or_introl eq_refl)) as (Fd & Fv).
destruct(allocate_free_node_head entry z tab nodes free successor id (proj1 M) N Link eq_refl Fd Fv Nonzero Node) as (Gz & Changed).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node) as (-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab successor next cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap free LayoutP Ix) as Ready.
destruct(constructed_leaf_fields pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as (Tag & Entry & Back).
rewrite word_mul_n2w in Tag.
split;[exact Tag|split;[exact Entry|split;[exact Back|split]]].
- intros off w Limit CountOff FreeOff Slot.
destruct(leaf_construction_header_result pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as (_ & Frame).
destruct(Post off w Limit FreeOff Slot) as (Dom & Cell).
split;[change(memaddrs fin (tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Dom|change(gas_cell fin tab off=Word w);rewrite Frame by assumption;exact Cell].
- intros a Above Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(constructed_leaf_other pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail a Above Out E D).
Qed.
End QKC.

Module QcN9.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb Qeb Qb9.
Import QGM QbrY Qpd Qrs QfT.
Import Qoa QJL.
Import Qam9 Qape QFP.
Lemma distinct_node_links nodes cap (i j:word 64):
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->i<>j ->
node_field_word nodes i(n2w 0)<>node_field_word nodes j(n2w 0).
Proof.
intros Room I J Diff E;apply Diff;apply word_eq_w2n;apply(f_equal w2n) in E.
rewrite(bounded_node_field nodes i(n2w 0)cap Room I ltac:(reflexivity)),(bounded_node_field nodes j(n2w 0)cap Room J ltac:(reflexivity)) in E;lia.
Qed.
Theorem release_pool_slot {F}(s:state 64 F) tab nodes frontier live slots i cap:
free_node_pool s tab nodes frontier live slots ->live i ->0<w2n i<w2n frontier ->
nodes_separate tab nodes cap ->w2n frontier<=cap+1 ->
free_node_pool(set_memory(free_leaf_memory(memory s)tab nodes i)s)tab nodes frontier(fun j=>live j /\ j<>i)(i::slots).
Proof.
intros([Domain Head] & Unique & All & Links) Live I Sep Limit.
rewrite Forall_forall in All.
assert(Header:(tab+n2w 72)%w<>node_field_word nodes i(n2w 0)).
{ apply(header_outside_nodes tab nodes cap i(n2w 0)72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity)). }
assert(H:theWord(memory s(tab+n2w 72)%w)=pool_head slots) by(unfold gas_cell in Head;rewrite Head;reflexivity).
assert(Fresh:~List.In i slots) by(intro In;exact(proj2(All i In) Live)).
split;[split;[exact Domain|unfold gas_cell,free_leaf_memory,put_link;cbn [set_memory memory pool_head hd];unfold combin.UPDATE;destruct(decide _);congruence]|].
split;[now constructor|split].
- constructor;[split;[exact I|tauto]|rewrite Forall_forall;intros j In;destruct(All j In);split;tauto].
- split.
+ unfold node_link,free_leaf_memory,put_link;cbn [set_memory memory];unfold combin.UPDATE;repeat destruct(decide _);congruence.
+ apply(pool_links_frame s _ nodes slots Links);intros j J.
destruct(All j J) as(B & Dead);assert(D:j<>i) by(intro E;subst j;contradiction).
assert(Header2:(tab+n2w 72)%w<>node_field_word nodes j(n2w 0)).
{ apply(header_outside_nodes tab nodes cap j(n2w 0)72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity)). }
destruct Sep as(_ & Room & _);pose proof(distinct_node_links nodes cap j i Room ltac:(lia) ltac:(lia) D) as Apart.
cbn [set_memory memory];unfold free_leaf_memory,put_link;unfold combin.UPDATE;repeat destruct(decide _);congruence.
Qed.
End QcN9.

Module QKi.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb Qeb Qb9.
Import QGM QbrY Qpd Qrs QfT.
Import Qoa QJL.
Import Qam9 Qape QFP.
Import QcN9 Qa8.
Lemma pool_write_frame {F}(s:state 64 F) tab nodes frontier live slots a v:
free_node_pool s tab nodes frontier live slots ->(tab+n2w 72)%w<>a ->
(forall j,List.In j slots ->node_field_word nodes j(n2w 0)<>a) ->
free_node_pool(set_memory(put_link(memory s)a v)s)tab nodes frontier live slots.
Proof.
intros([D H] & U & Safe & Links) Head Cells;split;[split;[exact D|unfold gas_cell,put_link,combin.UPDATE in *;cbn [set_memory memory];destruct(decide _);congruence]|].
split;[exact U|split;[exact Safe|apply(pool_links_frame s _ nodes slots Links)]].
intros j J;specialize(Cells j J);cbn [set_memory memory];unfold put_link,combin.UPDATE;destruct(decide _);congruence.
Qed.
Lemma pool_lane_distinct nodes cap (i j:word 64) off:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->off=8 \/off=16 ->
node_field_word nodes i(n2w 0)<>node_field_word nodes j(n2w off).
Proof.
intros Safe I J [->| ->] E;apply(f_equal w2n) in E;
rewrite (bounded_node_field nodes i(n2w 0) cap Safe I ltac:(reflexivity)) in E.
- rewrite(bounded_node_field nodes j(n2w 8)cap Safe J ltac:(reflexivity)) in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+8) in E;lia.
- rewrite(bounded_node_field nodes j(n2w 16)cap Safe J ltac:(reflexivity)) in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+16) in E;lia.
Qed.
Theorem repaired_node_pool {F}(s:state 64 F)tab nodes frontier live slots parent grand sibling leaf cap:
free_node_pool s tab nodes frontier live slots ->nodes_separate tab nodes cap ->w2n frontier<=cap+1 ->
live parent ->live sibling ->live leaf ->leaf<>parent ->
0<w2n parent<w2n frontier ->0<w2n leaf<w2n frontier ->w2n sibling<=cap ->w2n grand<=cap ->
free_node_pool(set_memory(free_leaf_memory(relink_memory(memory s)tab nodes parent grand sibling)tab nodes leaf)s)
tab nodes frontier(fun i=>(live i /\i<>parent) /\i<>leaf)(leaf::parent::slots).
Proof.
intros Pool Sep Next P S L Diff PB LB SB GB.
pose proof Pool as(_ & _ & Valid & _);rewrite Forall_forall in Valid.
set(m1:=put_link(memory s)(node_field_word nodes sibling(n2w 0))grand).
set(s1:=set_memory m1 s).
assert(A:free_node_pool s1 tab nodes frontier live slots).
{ apply(pool_write_frame s tab nodes frontier live slots _ grand Pool).
- apply(header_outside_nodes tab nodes cap sibling(n2w 0)72 Sep SB ltac:(reflexivity) ltac:(reflexivity)).
- intros j In;destruct(Valid j In) as(B & Dead).
apply(distinct_node_links nodes cap j sibling (proj1(proj2 Sep)) ltac:(lia) SB);intro Eq;subst j;contradiction. }
set(a:=relink_address m1 tab nodes parent grand).
set(s2:=set_memory(put_link m1 a sibling)s1).
assert(B:free_node_pool s2 tab nodes frontier live slots).
{ apply(pool_write_frame s1 tab nodes frontier live slots a sibling A).
- unfold a,relink_address;destruct(bool_decide(grand=n2w 0));[intro E;apply offset_equal in E;[lia|reflexivity|reflexivity]|].
destruct(bool_decide _);[exact(header_outside_nodes tab nodes cap grand(n2w 8)72 Sep GB ltac:(reflexivity) ltac:(reflexivity))|exact(header_outside_nodes tab nodes cap grand(n2w 16)72 Sep GB ltac:(reflexivity) ltac:(reflexivity))].
- intros j In;pose proof(proj1(Valid j In)) as Bound;unfold a,relink_address;destruct(bool_decide(grand=n2w 0)).
+ intro E;exact(header_outside_nodes tab nodes cap j(n2w 0)56 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity)(eq_sym E)).
+ destruct(bool_decide _);[exact(pool_lane_distinct nodes cap j grand 8 (proj1(proj2 Sep)) ltac:(lia) GB (or_introl eq_refl))|exact(pool_lane_distinct nodes cap j grand 16 (proj1(proj2 Sep)) ltac:(lia) GB (or_intror eq_refl))]. }
pose proof(release_pool_slot s2 tab nodes frontier live slots parent cap B P PB Sep Next) as Released.
exact(release_pool_slot _ tab nodes frontier _ (parent::slots) leaf cap Released (conj L Diff) LB Sep Next).
Qed.
End QKi.

Module QLn.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QjW QkG Qjx Qib Qjo QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb Qeb Qb9.
Import QGM QbrY Qpd Qrs QfT.
Import Qoa QJL.
Import Qam9 Qape QFP.
Import QcN9 Qa8.
Import QKi QhP Qh9 QG0 QGC QC2.




Lemma pool_memory_frame {F}(s t:state 64 F)tab nodes frontier live slots:
memory t=memory s ->memaddrs t=memaddrs s ->free_node_pool s tab nodes frontier live slots ->
free_node_pool t tab nodes frontier live slots.
Proof.
intros Mem Dom ([D V] & U & All & Links);split;[split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite Mem;exact V]|].
split;[exact U|split;[exact All|apply(pool_links_frame s t nodes slots Links);intros;now rewrite Mem]].
Qed.
End QLn.

Module QaJh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Import QKi Qoa QLn QPA.
Lemma prepared_pool_head m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(order_slot order last)))<=cap ->
load_table(prepared_delete m tab leaf) tab 72=load_table m tab 72.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(order_slot order last))) in *.
pose proof(header_outside_nodes tab nodes cap moved(n2w 16)72 (range_nodes_separated _ _ _ _ R) M ltac:(reflexivity) ltac:(lia)) as A.
destruct R as(T & N & O).
assert(B:(tab+n2w 72)%w<>order_slot order pos).
{ intro E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ O P),frame_slot_offset in E;pose proof(w2n_lt order);lia. }
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold load_table at 1;rewrite put_away by frame_offsets;unfold shuffled_from_input;fold order moved;unfold shuffled_memory;
destruct(bool_decide(pos=last));[reflexivity|rewrite put_away by exact A;rewrite put_away by exact B;reflexivity].
Qed.
Theorem nonroot_selected_pool {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in let sib:=repair_sibling m nodes leaf p in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
forall frontier slots,free_node_pool s tab nodes frontier live slots ->w2n frontier<=cap+1 ->
(forall i,live i ->0<w2n i<w2n frontier) ->
free_node_pool(set_memory(selected_delete m tab leaf)s)tab nodes frontier(bypass_live live p leaf)(leaf::p::slots).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
pose proof Tree as(Order & RootLive & Idx & Leaves).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(K:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
destruct(journal_sibling_role s nodes root bits live tag leaf Order Links L Nonroot) as(P & IP & Sib & Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=lookup_word m nodes p 0).
set(ready:=prepared_delete m tab leaf).
destruct(Leaves leaf L Leaf) as(PB & _);change(w2n(lookup_word m nodes leaf 16)<=cap) in PB.
destruct(Entries _ (positive_word_predecessor current Pos)) as(moved & Cell & ML & MT & MP).
assert(M:w2n(theWord(m(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite Cell;exact(Idx _ ML)).
assert(Head:load_table ready tab 56=root) by(rewrite <-H;apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->lookup_word ready nodes i 0=lookup_word m nodes i 0).
{ intros i I;rewrite <-N;apply(prepared_other_field _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->child_lane off ->lookup_word ready nodes i off=lookup_word m nodes i off).
{ intros i off V Internal Lane;rewrite <-N;apply(prepared_internal_children _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:repair_sibling ready nodes leaf p=sib).
{ unfold sib,repair_sibling;change(theWord(ready(node_field_word nodes p(n2w 8)))) with(lookup_word ready nodes p 8);
change(theWord(ready(node_field_word nodes p(n2w 16)))) with(lookup_word ready nodes p 16);
rewrite(Kid _ 8 P IP (or_introl eq_refl)),(Kid _ 16 P IP (or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g /\tag g<>bits /\(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap) by(destruct(classical_dec(g=n2w 0)) as[->|D];[apply N.le_0_l|exact(Idx _ (proj1(Grole D)))]).
assert(Final:selected_delete m tab leaf=free_leaf_memory(relink_memory ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with |- _ = ?rhs =>change(after_delete_links ready tab (load_table m tab 40) leaf=rhs) end;rewrite N;unfold after_delete_links;rewrite Head.
destruct(bool_decide(leaf=root)) eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold after_nonroot_repair;fold (lookup_word ready nodes leaf 0);rewrite(Pr leaf (Idx _ L));
fold p;fold (lookup_word ready nodes p 0);rewrite(Pr p (Idx _ P));fold g.
lazymatch goal with |- _ = ?rhs =>change(free_leaf_memory(relink_memory ready tab nodes p g (repair_sibling ready nodes leaf p))tab nodes leaf=rhs) end;rewrite SibReady;reflexivity. }
intros frontier slots Pool Max Bound.
assert(Prepared:free_node_pool(set_memory ready s) tab nodes frontier live slots).
{ destruct Pool as([Domain Val] & Unique & All & PoolLinks);split.
- split;[exact Domain|change(ready(tab+n2w 72)%w=Word(pool_head slots))].
rewrite(loaded_word ready(tab+n2w 72)%w);f_equal;change(load_table ready tab 72=pool_head slots).
unfold ready;rewrite(prepared_pool_head m tab leaf cap);[unfold load_table,gas_cell in *;unfold m;rewrite Val;reflexivity| | |];rewrite ?N,?O,?K;assumption.
- split;[exact Unique|split;[exact All|apply(pool_links_frame s (set_memory ready s)nodes slots PoolLinks)]].
intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In))as Range.
change(ready(node_field_word nodes i(n2w 0))=m(node_field_word nodes i(n2w 0))).
rewrite(loaded_word ready _),(loaded_word m _);f_equal;apply Pr;lia. }
rewrite Final.
assert(Ne:leaf<>p)by(intro Eq;apply IP;rewrite <-Eq;exact Leaf).
pose proof(repaired_node_pool(set_memory ready s)tab nodes frontier live slots p g sib leaf cap Prepared
(range_nodes_separated _ _ _ _ R)Max P (proj1 Sib)L Ne (Bound _ P)(Bound _ L)(Idx _ (proj1 Sib))GB)as Out.
destruct Out as(Header & U & Good & Q);split;[exact Header|split;[exact U|split;[|exact Q]]].
eapply Forall_impl;[|exact Good];intros i [B Dead];split;[exact B|unfold bypass_live;tauto].
Qed.
End QaJh.

Module Qcwu.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i.
Import QsT.
Import QfT.

Import Qbpo.
Import QaFi Qatn QB4 Qai5 QkN QSE Qac QaM.
Import Qbf4 QaTm Qbeb Qa5a.
Import QaRp Qa1n Qib.
Import Q5H Q0Y Qjx QSi QSs QrN QSg QGG.
Import Qci2.
Import QhP Q2m QXJ Qax4.
Section Paths.
Context (old new:word 64->N->word 64)(tag:word 64->word 64)(bits:word 64)(survives:word 64->Prop).
Hypothesis edge:forall i (side:bool),survives i ->tag i<>bits ->
let off:=if side then 16 else 8 in survives(new i off) /\child_path old tag bits(old i off)(new i off).
Lemma join_old_paths a b c:child_path old tag bits a b ->child_path old tag bits b c ->child_path old tag bits a c.
Proof. intros Left Right;induction Left;[exact Right|eapply below_child;eauto]. Qed.
Lemma expand_survivor_path a b:child_path new tag bits a b ->survives a ->survives b /\child_path old tag bits a b.
Proof.
intro Path;induction Path as[i|i side c leaf Internal Next Tail IH];intro At;[split;[exact At|constructor]|].
destruct(edge i side At Internal)as(C & Via);cbn zeta in C,Via;rewrite Next in C,Via;destruct(IH C)as(End & More).
split;[exact End|eapply below_child;[exact Internal|reflexivity|eapply join_old_paths;[exact Via|exact More]]].
Qed.
End Paths.
Theorem bypass_preserves_keys {F}(s t:state 64 F)nodes bits (live survives:word 64->Prop) tag stored:
(forall i,survives i ->live i) ->
(forall i(side:bool),survives i ->tag i<>bits ->let off:=if side then 16 else 8 in
survives(node_word t nodes i off) /\below s nodes tag bits(node_word s nodes i off)(node_word t nodes i off)) ->
(forall i q,survives i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q) ->
(forall i,live i ->w2n(tag i)<=w2n bits) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
partitioned_keys t nodes survives tag stored bits /\shared_key_prefix t nodes survives tag stored bits.
Proof.
intros Sub Edge Keys Bound Partition Prefix.
set(expand:=expand_survivor_path (node_word s nodes)(node_word t nodes)tag bits survives Edge).
split.
- intros i side leaf At Int Leaf Path;destruct(Edge i side At Int)as(C & Via);destruct(expand _ _ Path C)as(L & Tail).
assert(Q:w2n(tag i)<w2n bits)by(pose proof(Bound i(Sub i At));assert(w2n(tag i)<>w2n bits)by(intro E;apply Int;rewrite <-(n2w_w2n(tag i)),<-(n2w_w2n bits),E;reflexivity);lia).
rewrite(Keys leaf _ L Leaf Q);apply(Partition i side leaf(Sub i At)Int Leaf).
exact(join_old_paths _ _ _ _ _ _ Via Tail).
- intros i x y At X Y A B q Q;destruct(expand _ _ A At)as(L & P);destruct(expand _ _ B At)as(R & T).
assert(Small:w2n q<w2n bits)by(pose proof(Bound i(Sub i At));lia).
rewrite(Keys x _ L X Small),(Keys y _ R Y Small);exact(Prefix i x y(Sub i At)X Y P T q Q).
Qed.
End Qcwu.

Module QaJi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Import QKi Qoa QLn.
Import QC2 Qcwu QCq QXJ Q2m Qjx QbQv QPA.
Theorem nonroot_key_routing {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf stored:
let bits:=(bytes*n2w 8)%w in let m:=memory s in let after:=set_memory(selected_delete m tab leaf)s in
let p:=lookup_word m nodes leaf 0 in let new:=bypass_live live p leaf in
linked_journal_table s tab nodes order root bytes current cap live tag ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
(forall i q,new i ->tag i=bits ->w2n q<w2n bits ->key_bit after(stored i)q=key_bit s(stored i)q) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
partitioned_keys after nodes new tag stored bits /\shared_key_prefix after nodes new tag stored bits.
Proof.
intros bits m after p new Linked Pos L Tag Ne Keys.
pose proof Linked as(T & Links & Entries);pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Ord & _) & _).
pose proof(delete_linked_nonroot s tab nodes order root bytes current cap live tag leaf Linked Pos L Tag Ne)as(( _ & _ & _ & _ & _ & _ & _ & (Ord' & _) & _) & _).
pose proof(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag Ne)as(_ & _ & _ & Children).
set(sib:=repair_sibling m nodes leaf p);fold m bits after p new sib in Children,Ord'.
destruct(journal_sibling_role s nodes root bits live tag leaf Ord Links L Ne)as(P & Internal & Surv & _);fold m p sib in P,Internal,Surv.
apply(bypass_preserves_keys s after nodes bits live new tag stored);[intros i H;exact(proj1 H)| |exact Keys|intros i H;exact(proj1(proj2(Ord i H)))].
intros i side I Br;set(off:=if side then 16 else 8).
assert(Off:child_lane off)by(destruct side;[right|left];reflexivity).
assert(N:node_word after nodes i off=bypass_child p sib(node_word s nodes i off))by(exact(Children i off I Br Off)).
split.
- destruct(proj2(proj2(Ord' i I)) Br)as(l & h & LL & HH & VL & VH & _).
destruct side;unfold off;[rewrite(link_value _ _ _ _ _ (proj1 HH));exact VH|rewrite(link_value _ _ _ _ _ (proj1 LL));exact VL].
- rewrite N;unfold bypass_child;destruct(bool_decide(node_word s nodes i off=p))eqn:E;[|apply below_self].
apply bool_decide_spec in E;rewrite E;unfold sib,repair_sibling.
destruct(bool_decide _);[apply(below_child _ _ _ p true _ _ Internal eq_refl)|apply(below_child _ _ _ p false _ _ Internal eq_refl)];apply below_self.
Qed.
End QaJi.

Module QaJj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Import QbI QkU Qjx Qjo Qib Q2m.
Import alignment.
Lemma key_row_outside_journal tab keys ns ord cap stride a:
array_ranges tab ns ord cap ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n ns ->
contained_word keys((cap+1)*stride)a ->~journal_cell tab ns ord cap a.
Proof.
intros(Floor & NR & OR) KF KN (L & H) [(off & Off & Eq)|[(i & off & B & Off & Eq)|(i & B & Eq)]];apply(f_equal w2n)in Eq.
- destruct Off as[->|[->| ->]];rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ns);lia);lia.
- assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(bounded_node_field ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia) B ltac:(lia)),Of in Eq;lia.
- rewrite(order_slot_unsigned ord i cap OR B)in Eq;lia.
Qed.
Theorem delete_keeps_key_bits {F}(s:state 64 F)tab ks ns ord root size pos stride lanes cap live tag leaf i q:
let capbits:=n2w(size*8):word 64 in let addr:=Qjo.slot_address ks i stride in
indexed_rollback_table s tab ns ord root(n2w size)pos cap live tag ->
insertion_table_layout s tab ks ns ord pos size stride cap ->aligned 3 ks ->stride=8*lanes ->
0<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->w2n i<=cap ->w2n q<w2n capbits ->
key_bit(set_memory(selected_delete(memory s)tab leaf)s)addr q=key_bit s addr q.
Proof.
intros bits addr T Layout Ak Step Pos L Tag I Q.
destruct Layout as(R & KF & KN & Pc & Small & _).
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(row_query_segment ks i size stride lanes cap Ak Step Small I Fit)as(_ & Cells).
assert(A:addr=(ks+i*n2w stride)%w).
{ unfold addr,Qjo.slot_address,byte_offset;rewrite <-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Q;rewrite w2n_n2w in Q;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
assert(Same:forall a,query_words addr size a ->selected_delete(memory s)tab leaf a=memory s a).
{ intros a K;apply(indexed_delete_frame s tab ns ord root(n2w size)pos cap live tag leaf (word_points_to a(memory s a)) T L Tag Pos);[|reflexivity].
intros x Eq Z;change(x=a)in Eq;subst x;eapply(key_row_outside_journal tab ks ns ord cap stride a R KF KN);[apply Cells;now rewrite <-A|exact Z]. }
unfold key_bit,loaded_byte,mem_load_byte;cbn[memory be memaddrs set_memory];rewrite Same;[reflexivity|exists(w2n q/8);auto].
Qed.
End QaJj.

Module QAY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Import QbI QkU Qjx Qjo Qib Q2m.
Import alignment.
Import QXJ QaJh QaJi QaJj QPA Qoa Qagz QavM Qax4 Qab0 QCq QJX QcV Qcg Qjm.
Definition linked_row_at {F}(s:state 64 F)r pos next live tag slots root:=
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord pos size stride cap /\node_header s tab(pool_head slots)next cap stride /\
free_node_pool s tab ns next live slots /\pool_balance pos next slots /\0<w2n next<=cap /\(forall i,live i ->0<w2n i<w2n next) /\
linked_journal_table s tab ns ord root(n2w size)pos cap live tag /\
partitioned_keys s ns live tag(fun i=>Qjo.slot_address ks i stride)(n2w(size*8)) /\
shared_key_prefix s ns live tag(fun i=>Qjo.slot_address ks i stride)(n2w(size*8)).
Theorem selected_nonroot_layout {F}(s:state 64 F)r pos next live tag slots root leaf:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in
let after:=set_memory(selected_delete(memory s)tab leaf)s in let p:=lookup_word(memory s)ns leaf 0 in
aligned 3(array_keys a) ->1<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->leaf<>root ->
linked_row_at s r pos next live tag slots root ->
linked_row_at after r(pos-n2w 1)%w next(bypass_live live p leaf)tag(leaf::p::slots)(load_table(memory after)tab 56).
Proof.
intros a ns tab size after p Ak Count L Tag Ne (Layout & Head & Pool & Bal & Nx & Bound & Linked & Part & Pref).
set(ks:=array_keys a);set(ord:=array_order a);set(cap:=array_capacity a);set(stride:=table_stride r).
change(insertion_table_layout s tab ks ns ord pos size stride cap)in Layout.
pose proof Layout as(R & KF & KN & C & Width & Len & Str & Keys & Nodes & OldCount & Ord).
pose proof Linked as(Index & Parents & Entries).
assert(Pos:0<w2n pos)by lia.
pose proof(delete_linked_nonroot s tab ns ord root(n2w size)pos cap live tag leaf Linked Pos L Tag Ne)as Tree.
pose proof(nonroot_selected_pool s tab ns ord root(n2w size)pos cap live tag leaf Index Parents Entries Pos L Tag Ne next slots Pool ltac:(change(w2n next<=cap+1);change(0<w2n next<=cap)in Nx;lia) Bound)as Free.
fold p after in Free,Tree.
assert(Pred:w2n(pos-n2w 1)%w=w2n pos-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);reflexivity).
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->leaf_table_slot s tab off v ->leaf_table_slot after tab off v).
{ intros off v O A B D [Dom Word];split;[exact Dom|unfold gas_cell;change(selected_delete(memory s)tab leaf(tab+n2w off)%w=panSem.Word v);rewrite(indexed_delete_stable_header s tab ns ord root(n2w size)pos cap live tag leaf off Index L Tag Pos O A B D);exact Word]. }
assert(Cnt:leaf_table_slot after tab 24(pos-n2w 1)%w)by(exact(proj1(proj2(proj2(proj2(proj1 Tree)))))).
split.
- change(insertion_table_layout after tab ks ns ord(pos-n2w 1)%w size stride cap).
unfold insertion_table_layout;repeat first[assumption|solve[lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
- split.
+ intros off v Cases;destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first[exact(proj1 Free)|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply Head;auto 8]].
+ split;[exact Free|split].
* unfold pool_balance in Bal|-*;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;rewrite Pred.
assert(E':(w2n pos-1=?0)=false)by(apply N.eqb_neq;lia);rewrite E';change(w2n next=2*(w2n pos-1)+N.of_nat(S(S(length slots))));rewrite !Nat2N.inj_succ;lia.
* split;[exact Nx|split;[intros i V;exact(Bound i(proj1 V))|split;[exact Tree|]]].
set(stored:=fun i=>Qjo.slot_address ks i stride)in *.
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Part.
change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Pref.
change(partitioned_keys after ns (bypass_live live p leaf)tag stored(n2w(size*8)) /\shared_key_prefix after ns (bypass_live live p leaf)tag stored(n2w(size*8))).
replace(n2w(size*8):word 64)with((n2w size*n2w 8)%w:word 64) in Part,Pref|-* by(apply word_mul_n2w).
apply(nonroot_key_routing s tab ns ord root(n2w size)pos cap live tag leaf stored Linked Pos L Tag Ne);[|exact Part|exact Pref].
intros i q V _ Short;apply(delete_keeps_key_bits s tab ks ns ord root size pos stride(table_lanes r)cap live tag leaf i q Index Layout Ak eq_refl Pos L Tag).
-- pose proof(Bound i(proj1 V));change(0<w2n next<=cap)in Nx;lia.
-- rewrite <-word_mul_n2w;exact Short.
Qed.
End QAY.

Module QNt.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Theorem recycled_first_leaf {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\insertion_table_layout t tab ks ns ord(n2w 1)size stride cap /\
node_header t tab(pool_head rest)next cap stride /\free_node_pool t tab ns next(fun j=>j=i)rest /\pool_balance(n2w 1)next rest /\
valid_field t ns i 24(n2w(size*8)) /\memory t(order_slot ord(n2w 0))=Word i /\node_link t ns i 16(n2w 0) /\node_link t ns i 0(n2w 0).
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head (Free & ND & All & Link & Tail) Balance Max M T V Run.
inversion All as[|? ? [Ix _] Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
pose proof Layout as(R & KF & KN & P & W & Len & Str & Keys & Ns & Count & Ord).
pose proof(range_nodes_separated _ _ _ _ R)as Sep;pose proof R as(Floor & NR & OR).
assert(Access:memaddrs s(node_field_word ns i(n2w 0))).
{ rewrite(proj2 M);apply heap_word_access.
- rewrite(bounded_node_field ns i(n2w 0) cap(proj1(proj2 Sep))ltac:(lia) ltac:(reflexivity));lia.
- rewrite(bounded_node_field ns i(n2w 0) cap(proj1(proj2 Sep))ltac:(lia) ltac:(reflexivity));change(w2n heap_limit)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(node_field_word ns i(n2w 0))mod 8=0).
rewrite(bounded_node_field ns i(n2w 0) cap(proj1(proj2 Sep))ltac:(lia) ltac:(reflexivity));change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n i*32+0)with(w2n ns+(w2n i*4)*8)by lia;rewrite N.Div0.mod_add;exact Align. }
assert(L:valid_field s ns i 0(pool_head rest))by(exact(conj Link Access)).
assert(B:w2n i<=cap)by lia;assert(Zero:w2n(n2w 0:word 64)<cap)by(change(0<cap);lia).
destruct(recycled_leaf_layout s t tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Id & G & H & Lay).
destruct(recycled_leaf_effect s t tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Tag & Cell & Back & _ & Keep).
pose proof(recycled_leaf_parent s t tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as Parent.
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|split]]]].
- split;[apply H;left;reflexivity|split;[exact Unique|split]].
+ rewrite Forall_forall in Others|-*;intros j J;split;[exact(proj1(Others j J))|intro E;subst j;contradiction].
+ apply(pool_links_frame s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB.
apply Keep.
* rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl);lia.
* intros(off & Off & Eq);assert(Small:off<32)by(destruct Off as[<-|[<-|[<-|[<-|[]]]]];lia);apply(node_address_unique ns ord cap j i 0 off NR ltac:(lia) B ltac:(reflexivity) Small)in Eq;destruct Eq as[Eq _];subst j;contradiction.
* intro Eq;apply(f_equal w2n)in Eq;rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl),(order_slot_unsigned ord(n2w 0)cap OR (N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
* intro Eq;exact(header_outside_nodes tab ns cap j(n2w 0)24 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
* intro Eq;exact(header_outside_nodes tab ns cap j(n2w 0)72 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- split;[|exact(conj Tag(conj Cell(conj Back Parent)))];unfold pool_balance in Balance|-*.
change(w2n next=1+N.of_nat(S(length rest)))in Balance;change(w2n next=2+N.of_nat(length rest));rewrite Nat2N.inj_succ in Balance;lia.
Qed.
End QNt.

Module QaJk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Import QKi Qoa QLn.
Import QC2 Qcwu QCq QXJ Q2m Qjx QbQv QPA.
Lemma terminal_root_only {F}(s:state 64 F)ns root bits live tag:
ordered_nodes s ns bits live tag ->journal_parent_links(memory s)ns root bits live tag ->tag root=bits ->
forall i,live i ->i=root.
Proof.
intros Ord Links Terminal;destruct Links as[Nz Root Children Dist Parent].
intros i;remember(w2n(tag i))as rank eqn:Size;revert i Size;induction rank as[n IH]using(well_founded_induction N.lt_wf_0).
intros i E Alive;destruct(classical_dec(i=root))as[Eq|Different];[exact Eq|].
destruct(Parent i Alive Different)as(P & Int & Edge);set(p:=lookup_word(memory s)ns i 0)in P,Int,Edge.
destruct(proj2(proj2(Ord p P))Int)as(l & h & LL & HH & VL & VH & SL & SH).
rewrite(read_valid_lookup_field _ _ _ _ _ LL),(read_valid_lookup_field _ _ _ _ _ HH)in Edge.
assert(Lt:w2n(tag p)<n)by(destruct Edge as[<-|<-];lia).
pose proof(IH _ Lt p eq_refl P)as Eq;rewrite Eq,Terminal in Int;contradiction.
Qed.
Lemma multiple_entries_internal_root {F}(s:state 64 F)tab ns ord root bytes pos cap live tag:
linked_journal_table s tab ns ord root bytes pos cap live tag ->1<w2n pos ->tag root<>(bytes*n2w 8)%w.
Proof.
intros((Ranges & Count & Len & Pos & Nodes & Order & Root & (Tree & _) & _) & Parents & Entries) Many Terminal.
pose proof(terminal_root_only s ns root _ live tag Tree Parents Terminal)as Unique.
destruct(Entries (n2w 0)ltac:(change(0<w2n pos);lia))as(a & _ & La & _ & A).
destruct(Entries (n2w 1)ltac:(change(1<w2n pos);lia))as(b & _ & Lb & _ & B).
rewrite(Unique a La)in A;rewrite(Unique b Lb),A in B;discriminate.
Qed.
End QaJk.

Module QaIA.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Definition singleton_row {F}(s:state 64 F) r:=
let arr:=table_arrays_at r in let tab:=table_address r in let ns:=array_nodes arr in let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity arr in
exists root next slots,insertion_table_layout s tab(array_keys arr)ns(array_order arr)(n2w 1) size stride cap /\
node_header s tab(pool_head slots)next cap stride /\ free_node_pool s tab ns next(fun i=>i=root)slots /\
pool_balance(n2w 1)next slots /\0<w2n root<w2n next /\w2n next<=cap /\leaf_table_slot s tab 56 root /\
ordered_nodes s ns(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) /\node_link s ns root 16(n2w 0).
Lemma singleton_row_after_delete {F}(s t:state 64 F)r hp:
reusable_instance_ready s hp r ->singleton_row s r ->code s=guest_table ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r).
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & _) (root & next & slots & Layout & Head & Pool & Bal & R & Lim & Root & Tree & Back) C T Run.
exact(proj1(singleton_release_contents s t hp (table_address r)(table_arrays_at r)(table_bytes r)(table_stride r)root next slots Min Ak An Ao End Layout Head Pool Bal R Lim Root Tree Back C T Run)).
Qed.
Import QaJ QaI Qpj Qb2B Qbh Qaq Qaj Qar.
End QaIA.

Module QaK8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Import QKi Qoa QLn.
Import QC2 Qcwu QCq QXJ Q2m Qjx QbQv QPA.
Lemma singleton_pool_unique {F}(s:state 64 F)tab nodes next (live:word 64->Prop)slots:
free_node_pool s tab nodes next live slots ->pool_balance(n2w 1)next slots ->
(forall i,live i ->0<w2n i<w2n next) ->forall i j,live i ->live j ->i=j.
Proof.
intros(_ & Unique & Valid & _) Bal Range i j I J;destruct(classical_dec(i=j))as[Eq|Diff];[exact Eq|exfalso].
rewrite Forall_forall in Valid;set(items:=i::j::slots).
assert(ND:List.NoDup items).
{ constructor;[intros[Eq|Hit];[congruence|exact(proj2(Valid i Hit)I)]|constructor;[intro Hit;exact(proj2(Valid j Hit)J)|exact Unique]]. }
set(num:=fun w:word 64=>N.to_nat(w2n w)).
assert(Inj:forall x y,num x=num y ->x=y).
{ intros x y Eq;unfold num in Eq;apply N2Nat.inj in Eq;rewrite <-(n2w_w2n x),<-(n2w_w2n y),Eq;reflexivity. }
assert(Mapped:List.NoDup(map num items)).
{ induction ND as[|x xs Sep ND IH];[constructor|constructor;[intro In;apply in_map_iff in In as(y & Eq & Y);apply Sep;rewrite <-(Inj y x Eq);exact Y|exact IH]]. }
assert(Sub:List.incl(map num items)(List.seq 1 (N.to_nat(w2n next)-1))).
{ intros x X;apply in_map_iff in X as(y & <- & Y);apply in_seq.
assert(B:0<w2n y<w2n next).
{ destruct Y as[<-|[<-|Hit]];[exact(Range i I)|exact(Range j J)|exact(proj1(Valid y Hit))]. }
unfold num;lia. }
pose proof(NoDup_incl_length Mapped Sub)as Too;rewrite length_map,length_seq in Too;unfold items in Too;cbn[length]in Too.
unfold pool_balance in Bal;change(w2n next=2+N.of_nat(length slots))in Bal;lia.
Qed.
End QaK8.

Module QvA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Import QbI QkU Qjx Qjo Qib Q2m.
Import alignment.
Import QXJ QaJh QaJi QaJj QPA Qoa Qagz QavM Qax4 Qab0 QCq QJX QcV Qcg Qjm.
Import QLn QAY QaJk.
Lemma linked_row_memory_frame {F}(s t:state 64 F)r pos next live tag slots root:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
linked_row_at s r pos next live tag slots root ->linked_row_at t r pos next live tag slots root.
Proof.
intros M D B (Layout & Head & Pool & Balance & Nx & Bound & Tree & Part & Pref).
pose proof(pool_memory_frame s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|split;[exact Tree|exact(conj Part Pref)]]]]]]].
Qed.
Theorem returning_linked_delete {F}(s t:state 64 F)r pos next live tag slots root:
let tab:=table_address r in let ns:=array_nodes(table_arrays_at r) in let size:=table_bytes r in
aligned 3(array_keys(table_arrays_at r)) ->1<w2n pos ->linked_row_at s r pos next live tag slots root ->
code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,live leaf /\tag leaf=(n2w size*n2w 8)%w /\leaf<>root /\
let p:=lookup_word(memory s)ns leaf 0 in
linked_row_at t r(pos-n2w 1)%w next(bypass_live live p leaf)tag(leaf::p::slots)(load_table(memory t)tab 56).
Proof.
intros tab ns size Ak Many Rep C T Run;pose proof Rep as(_ & _ & _ & _ & _ & _ & Linked & _).
pose proof Linked as(Index & _).
destruct(indexed_successful_delete s t tab ns _ root(n2w size)pos _ live tag Index C T Run)as(leaf & L & Tag & _ & M).
assert(D:leaf<>root)by(intro E;apply(multiple_entries_internal_root _ _ _ _ _ _ _ _ _ _ Linked Many);now rewrite <-E).
exists leaf;split;[exact L|split;[exact Tag|split;[exact D|]]].
pose proof(selected_nonroot_layout s r pos next live tag slots root leaf Ak Many L Tag D Rep)as Post.
set(after:=set_memory(selected_delete(memory s)tab leaf)s).
rewrite M;apply(linked_row_memory_frame after t);[exact M|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact Post].
Qed.
Lemma linked_contents {F}(s:state 64 F)r hp pos next live tag slots root:
let a:=table_arrays_at r in 1<=array_half a ->aligned 3(array_keys a) ->aligned 3(array_nodes a) ->aligned 3(array_order a) ->
w2n(array_order a)+(array_capacity a+1)*8<=w2n hp ->0<w2n pos ->linked_row_at s r pos next live tag slots root ->
reusable_table_contents s hp(table_address r)(table_bytes r)(table_stride r)a.
Proof.
intros a Min Ak An Ao End Pos (Layout & Head & Pool & Bal & Nx & Bound & (Index & _) & Part & Pref).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists pos,next,live,slots;split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|right;split;[exact Pos|exists root,tag;exact(conj Index(conj Part Pref))]]]]]]].
Qed.
End QvA.

Module Qlz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Import QbI QkU Qjx Qjo Qib Q2m.
Import alignment.
Import QXJ QaJh QaJi QaJj QPA Qoa Qagz QavM Qax4 Qab0 QCq QJX QcV Qcg Qjm.
Import QLn QAY QaJk.
Import QaBn QaIA QaK8 QvA QKb.
Lemma linked_single_row {F}(s:state 64 F)r next live tag slots root:
linked_row_at s r(n2w 1)next live tag slots root ->singleton_row s r.
Proof.
intros(Layout & Head & Pool & Bal & Nx & Bound & (Index & Links & Entries) & Part & Pref).
pose proof Index as(Ranges & P & Len & Count & Ns & O & Root & (Ord & Live & _) & Last).
pose proof(singleton_pool_unique s _ _ _ _ _ Pool Bal Bound)as Single.
destruct(Entries(n2w 0)ltac:(reflexivity))as(i & Cell & I & Bits & Back).
pose proof(Single i root I Live)as Eq;subst i.
exists root,next,slots;split;[exact Layout|split;[exact Head|split]].
- destruct Pool as(H & U & Valid & L);split;[exact H|split;[exact U|split;[|exact L]]].
eapply Forall_impl;[|exact Valid];intros i [B D];split;[exact B|intros ->;contradiction].
- split;[exact Bal|split;[exact(Bound root Live)|split;[exact(proj2 Nx)|split;[exact Root|split]]]].
+ intros i ->;destruct(Ord root Live)as(Tag & _);rewrite Bits in Tag;split;[exact Tag|split;[lia|tauto]].
+ unfold node_link;rewrite(loaded_word _ _);f_equal;exact Back.
Qed.
Definition linked_or_empty {F}(s:state 64 F)r:=
root_known_empty s(table_address r) \/exists pos next live tag slots root,0<w2n pos /\linked_row_at s r pos next live tag slots root.
Theorem linked_member_delete {F}(s t:state 64 F) hp r ret:
reusable_instance_ready s hp r ->linked_or_empty s r ->code s=guest_table ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r) /\linked_or_empty t r.
Proof.
intros Ready Shape C T Run;destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(unsuccessful_deletion_preserves_frame s t ret C Run Miss)as Eq.
assert(Mem:memory t=memory s)by exact(f_equal (@memory 64 F)Eq).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct Ready as(Base & Width & Wide & Rep);split.
- apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _)Width eq_refl Dom Byte);intros;now rewrite Mem.
- destruct Shape as[Empty|(pos & next & live & tag & slots & root & P & Rep')].
+ left;unfold root_known_empty,gas_cell in *;now rewrite Mem.
+ right;exists pos,next,live,tag,slots,root;split;[exact P|exact(linked_row_memory_frame s t _ _ _ _ _ _ _ Mem Dom Byte Rep')]. }
subst ret;destruct Shape as[Empty|(pos & next & live & tag & slots & root & P & Rep)].
{ pose proof(empty_delete_returns_zero s t _ _ C T Empty Run);discriminate. }
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite <-(n2w_w2n pos),One;reflexivity);subst pos.
pose proof(linked_single_row s r next live tag slots root Rep)as Single;split;[exact(singleton_row_after_delete s t r hp Ready Single C T Run)|left].
destruct Single as(i & frontier & free & Layout & Head & Pool & Bal & I & Limit & Root & Order & Back).
destruct Layout as(Ranges & _ & _ & _ & _ & Len & _ & _ & Nodes & Count & _).
exact(proj2(proj1(proj2(remove_last_live_node s t _ _ i _ (array_capacity(table_arrays_at r)) frontier free Pool Bal I ltac:(lia) (range_nodes_separated _ _ _ _ Ranges) C T Len Nodes Root Count Order Back Run)))).
- destruct Ready as(_ & _ & _ & Min & Ak & An & Ao & End & _).
destruct(returning_linked_delete s t r pos next live tag slots root Ak ltac:(lia) Rep C T Run)as(i & L & Tag & D & Post).
assert(Pred:0<w2n(pos-n2w 1)%w)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);change(0<w2n pos-1);lia).
split;[eapply linked_contents;[exact Min|exact Ak|exact An|exact Ao|exact End|exact Pred|exact Post]|right;do 6 eexists;exact(conj Pred Post)].
Qed.
End Qlz.

Module Qddn.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qg0 Qaw Qa2 Qcg.
Import Qlz QaIA QAY QvA Qckg QXJ Q2m QaJ QKB.
Import QbVJ Qb1Z Qpd Qeb QaX Qgi Qeh.
Import Q1B QbVI QPA QavM Qab0 QKi QCq QcU Qh9 QhP QJQ.
Lemma concrete_single_linked {F}(s:state 64 F)r idx next slots:
let a:=table_arrays_at r in let tab:=table_address r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
0<w2n idx<w2n next ->w2n next<=cap ->
insertion_table_layout s tab keys nodes order(n2w 1)size stride cap ->node_header s tab(pool_head slots)next cap stride ->
free_node_pool s tab nodes next(fun i=>i=idx)slots ->pool_balance(n2w 1)next slots ->leaf_table_slot s tab 56 idx ->
ordered_nodes s nodes(n2w(size*8))(fun i=>i=idx)(fun _=>n2w(size*8)) ->
memory s(order_slot order(n2w 0))=Word idx ->node_link s nodes idx 16(n2w 0) ->node_link s nodes idx 0(n2w 0) ->
linked_row_at s r(n2w 1)next(fun i=>i=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap B Max Layout Head Pool Bal Root Tree Entry Back Parent.
split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[change(0<w2n next<=cap);lia|split;[intros i ->;exact B|]]]]]].
split;[|split;[apply singleton_key_partition|apply singleton_shared_prefix]].
change(linked_journal_table s tab nodes order idx(n2w size)(n2w 1)cap(fun j=>j=idx)(fun _=>n2w(size*8))).
destruct Layout as(R & _ & _ & P & _ & Len & _ & _ & Ns & Count & Ord).
split.
- split;[exact R|split;[exact P|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
+ split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;change(w2n idx<=cap);lia|]]].
intros i -> _;split;[unfold node_word,node_link in *;rewrite Back;apply N.le_0_l|contradiction].
+ intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite <-(n2w_w2n j),E;exists idx;auto.
- rewrite word_mul_n2w;split.
+ constructor;[intros i -> Eq;rewrite Eq in B;change(0<0<w2n next)in B;lia|unfold lookup_word,node_link in *;rewrite Parent;reflexivity|intros i off Alive Int;contradiction|intros i Alive Int;contradiction|intros i -> D;contradiction].
+ intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite <-(n2w_w2n j),E.
exists idx;split;[exact Entry|split;[reflexivity|split;[reflexivity|unfold lookup_word,node_link in *;rewrite Back;reflexivity]]].
Qed.
End Qddn.

Module QNu.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qg0 Qaw Qa2 Qcg.
Import Qlz QaIA QAY QvA Qckg QXJ Q2m QaJ QKB.
Import QbVJ Qb1Z Qpd Qeb QaX Qgi Qeh.
Import Q1B QbVI QPA QavM Qab0 QKi QCq QcU Qh9 QhP QJQ.
Import Qddn QH3 QiW.
Theorem publish_recycled_singleton {F}(s t:state 64 F)r idx next slots ret:
let a:=table_arrays_at r in let tab:=table_address r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
0<w2n idx<w2n next ->w2n next<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")idx ->
insertion_table_layout s tab keys nodes order(n2w 1)size stride cap ->node_header s tab(pool_head slots)next cap stride ->
free_node_pool s tab nodes next(fun j=>j=idx)slots ->pool_balance(n2w 1)next slots ->
valid_field s nodes idx 24(n2w(size*8)) ->memory s(order_slot order(n2w 0))=Word idx ->node_link s nodes idx 16(n2w 0) ->node_link s nodes idx 0(n2w 0) ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->globals t=globals s /\linked_row_at t r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap Inside Max T I Layout Head Pool Bal Tag Entry Back Parent Run.
assert(Ix:w2n idx<=cap)by lia;set(pos:=n2w 0:word 64);assert(P:w2n pos<=cap)by apply N.le_0_l.
pose proof(publish_parent s t tab nodes order cap idx ret(proj1 Layout)Ix T I Parent Run)as Parent'.
destruct Layout as (R & KL & KR & PC & Width & L & S & K & N & C & O).
destruct(publish_allocated_leaf s t tab idx nodes order pos size cap cap ret ltac:(lia) R Ix P T I C N O Tag Entry Run)
as (ns & ord & capacity & _ & _ & _ & _ & _ & NewN & NewO & Root & Order & Tree).
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot u tab off w).
{ intros off w B D [Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold gas_cell;rewrite Other;[exact Old|]].
intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity) ltac:(discriminate) N)) as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity) ltac:(discriminate) O)) as CO.
change (leaf_table_slot u tab 40 ns) in NewN;change (leaf_table_slot u tab 48 ord) in NewO.
destruct NewN as [_ EN];destruct NewO as [_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as <-;injection EO as <-.
split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
apply(linked_row_memory_frame u (empty_locals u) r (n2w 1) next (fun j=>j=idx)(fun _=>n2w(size*8)) slots idx eq_refl eq_refl eq_refl).
apply(concrete_single_linked u r idx next slots Inside Max).
- change(insertion_table_layout u tab keys nodes order(n2w 1)size stride cap);unfold insertion_table_layout;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split].
- intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- destruct Pool as(H & Unique & All & Links);split;[eapply Keep;[reflexivity|discriminate|exact H]|split;[exact Unique|split;[exact All|]]].
apply(pool_links_frame s u nodes slots Links);intros j J;rewrite Forall_forall in All;pose proof(proj1(All j J))as JB;apply Other;intro Eq;exact(header_outside_nodes tab nodes cap j(n2w 0)56 (range_nodes_separated _ _ _ _ R) ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- exact Bal.
- exact Root.
- exact Tree.
- exact Order.
- unfold node_link;rewrite Other;[exact Back|intro Eq;exact(header_outside_nodes tab nodes cap idx(n2w 16)56 (range_nodes_separated _ _ _ _ R) Ix eq_refl eq_refl(eq_sym Eq))].
- exact Parent'.
Qed.
End QNu.

Module QNS.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Theorem recycled_first_arm {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\linked_row_at t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Inside _] TailFree];subst.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(PoolEn:free_node_pool entry tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(recycled_first_leaf entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)
as(Id & G & Lay & H & New & B & Tag & Cell & Back & Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(PoolPre:free_node_pool pre tab ns next(fun j=>j=i)rest)by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl New)).
destruct(publish_recycled_singleton pre u r i next rest ret Inside Max (bind_other s (strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(bind_same _ _ _) Lay H PoolPre B Tag Cell Back Parent Tail)as(Glob & Linked).
split;[change(globals u=globals s);rewrite Glob;exact G|eapply(linked_row_memory_frame u);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End QNS.

Module QN6.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Theorem recycled_empty_set {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\linked_row_at t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[res|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab i next cap stride)by(unfold node_header,gas_cell;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab ks ns ord(n2w 0)size stride cap)by(change(insertion_table_layout z tab ks ns ord(n2w 0)size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
assert(Pool0:free_node_pool st0 tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s st0 _ _ _ _ _ Mem Dom Pool)).
destruct(recycled_first_arm st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max (mapped_preserved _ entry _ _ Call M) T0 V0 R)as(Globals & Linked).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|apply(linked_row_memory_frame fin);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End QN6.

Module QNZ.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 QCq Qg0 Qaw Qa2 Qcg.
Import Qlz QaIA QAY QvA Qckg QXJ Q2m QaJ QKB.
Import QbVJ Qb1Z Qpd Qeb QaX Qgi Qeh.
Theorem fresh_first_linked_set {F}(s t:state 64 F)r hp value ret:
let tab:=table_address r in let a:=table_arrays_at r in let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
table_contents s hp tab size stride a ->root_known_empty s tab ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\linked_row_at t r(n2w 1)(n2w 2)(fun i=>i=n2w 1)(fun _=>n2w(size*8))[](n2w 1).
Proof.
intros tab a size stride cap(Min & _ & _ & _ & _ & Shape) Empty M T V Run.
assert(Cap:2<=cap)by(unfold cap,array_capacity;lia).
assert(LayHead:insertion_table_layout s tab(array_keys a)(array_nodes a)(array_order a)(n2w 0)size stride cap /\node_header s tab(n2w 0)(n2w 1)cap stride).
{ destruct Shape as[(L & H & _)|(pos & next & (_ & root & live & tag & (Index & _) & Bound) & _ )];[exact(conj L H)|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
destruct LayHead as(Layout & Head).
destruct(empty_table_set_ready s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia) ltac:(change(0<cap);lia) Layout Run)as(G & Ready).
pose proof(empty_table_set_parent s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia) ltac:(change(0<cap);lia) Layout Run)as Parent.
split;[exact G|];pose proof Ready as(L & H & _).
split;[exact L|split;[exact H|split;[eapply fresh_empty_pool;exact H|split;[reflexivity|split;[change(0<2<=cap);lia|split;[intros i ->;change(0<1<2);lia|]]]]]].
split;[exact(singleton_linked t tab (array_keys a)(array_nodes a)(array_order a)size stride cap ltac:(lia)Ready Parent)|split;[apply singleton_key_partition|apply singleton_shared_prefix]].
Qed.
End QNZ.

Module QbLD.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab Qbm1 Qa1 Qfv QYi QaYT Qbzh QbGY QQm QbE QaG.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QY Qad Qaj QgH QmE QvN QpE QgE Qcu Qaq QaF QaN QaZ Qa7N Qana QuP Q1Y QHn.



Definition access_count_delta (m:word_heap) child ti ni:=
w2n(load_table m (load_table m child ti) 24)-w2n(load_table m child ni).

Lemma rollback_delta_replay {F} tab bytes saved m:
@journal_memory F tab bytes m ->
exists fuel n,rollback_pass_bound fuel (N.to_nat(w2n(bytes*n2w 8)%w)) m tab saved=Some n /\
N.of_nat n<=heap_node_limit /\ N.of_nat n<=w2n(load_table m tab 24)-w2n saved.
Proof.
intros Layout;destruct Layout as[Empty|(st & nodes & order & root & count & cap & live & tag & <- & Linked)].
- destruct(N.leb_spec (w2n(load_table m tab 24))(w2n saved))as[Idle|Active].
+ exists O,O;split;[cbn [rollback_pass_bound];assert((w2n(load_table m tab 24)<=?w2n saved)=true)as A by(apply N.leb_le;exact Idle);rewrite A;reflexivity|cbn;lia].
+ destruct(empty_pass_estimate (N.to_nat(w2n(bytes*n2w 8)%w)) m tab saved Empty)as(n & R & B).
exists 1%nat,n;split;[exact R|rewrite reflected_heap_node_limit;lia].
- assert(L:@journal_memory F tab bytes(memory st))by(right;exists st,nodes,order,root,count,cap,live,tag;auto).
destruct(linked_journal_pass_bound tab bytes saved (memory st) L)as(n & R & B).
eexists;exists n;split;[exact R|split;[|exact B]].
pose proof Linked as((Range & Pos & _ & [_ Count] & _) & _);unfold load_table,gas_cell in *;rewrite Count in B;
change(N.of_nat n<=w2n count-w2n saved)in B.
pose proof(table_array_capacity _ _ _ _ Range).
lia.
Qed.
End QbLD.

Module QaJX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qbm1 QG QJ QQ Qa7N Qana QbE Qa82 QuP.
Open Scope N_scope.

Import QaF QaN QaRr Qlz QvA QAY Qbzh QbLD Qcg Qar QaX Q1Y Qfz QHn QY QhP.
Lemma linked_row_journal_memory {F}(s:state 64 F)r:
linked_or_empty s r ->@journal_memory F(table_address r)(n2w(table_bytes r))(memory s).
Proof.
intros[Empty|(pos & next & live & tag & slots & root & P & _ & _ & _ & _ & _ & _ & Linked & _)].
- left;unfold load_table,root_known_empty,gas_cell in *;rewrite Empty;reflexivity.
- right;exists s,(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),root,pos,(array_capacity(table_arrays_at r)),live,tag;auto.
Qed.
End QaJX.

Module Qb2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Import QbI QkU Qjx Qjo Qib Q2m.
Import alignment.
Import QXJ QaJh QaJi QaJj QPA Qoa Qagz QavM Qax4 Qab0 QCq QJX QcV Qcg.
Import QLn QAY QaJk.
Import QaBn QaIA QaK8 QvA QKb.
Import Qlz Qjm QaJX QH1 QuP QkN.
Definition truncate_row {F}(s:state 64 F)hp r:=reusable_instance_ready s hp r /\linked_or_empty s r.
Lemma truncate_row_data {F}(s t:state 64 F)hp r:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->truncate_row s hp r ->truncate_row t hp r.
Proof.
intros M D B ((Base & Width & Wide & Rep) & L);split.
- split;[exact Base|split;[exact Width|split;[exact Wide|]]];apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _)Width eq_refl D B);intros;now rewrite M.
- destruct L as[Empty|(pos & next & live & tag & slots & root & Pos & Linked)];[left;unfold root_known_empty,gas_cell in *;now rewrite M|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(linked_row_memory_frame s t _ _ _ _ _ _ _ M D B Linked)].
Qed.
Lemma truncate_row_frame {F}(s t:state 64 F)hp r:state_frame t=state_frame s ->truncate_row s hp r ->truncate_row t hp r.
Proof. intro E;apply(truncate_row_data s t hp r (f_equal (@memory 64 F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)). Qed.
Theorem truncate_body_row {F}(s t:state 64 F)hp r:
mapped s ->has_word s(strlit "t")(table_address r) ->truncate_row s hp r ->evaluate(truncate_body,s)=(None,t) ->
locals t=locals s /\truncate_row t hp r.
Proof.
intros M T Live Run;destruct(actual_truncate_deletion s t(proj1 M)Run)as(Loc & ret & (args & ls & sh & en & last & Lookup & At & Vars & Del & End & Tab) & _).
split;[exact Loc|];destruct(truncate_row_frame s en hp r At Live)as(Ready & Links).
assert(Code:code en=guest_table)by(rewrite(f_equal (@code 64 F)At:code en=code s);exact(proj1 M)).
destruct(linked_member_delete en last hp r ret Ready Links Code (Tab _ T)Del)as(Rep & Shape).
apply(truncate_row_frame last t hp r End);split;[destruct Ready as(Base & Width & Wide & _);exact(conj Base(conj Width(conj Wide Rep)))|exact Shape].
Qed.
Theorem reached_truncate_row {F}(s t:state 64 F)hp r saved:
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "n")saved ->truncate_row s hp r ->truncate_reached s t ->
mapped t /\has_word t(strlit "t")(table_address r) /\has_word t(strlit "n")saved /\truncate_row t hp r.
Proof.
intros M T N Live Reach;induction Reach as[|st u Path IH On Body];[auto|].
destruct IH as(Map & Tab & Cut & Row).
assert(Dec:truncate_row(dec_clock st)hp r)by(apply(truncate_row_frame st _ hp r);[unfold state_frame,dec_clock;destruct st;reflexivity|exact Row]).
destruct(truncate_body_row (dec_clock st)u hp r Map Tab Dec Body)as(Loc & Kept).
split;[exact(mapped_preserved _ _ _ _ Body Map)|split;[unfold has_word;rewrite Loc;exact Tab|split;[unfold has_word;rewrite Loc;exact Cut|exact Kept]]].
Qed.
End Qb2.

Module QwG.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Theorem empty_linked_set {F}(s t:state 64 F)hp r value ret:
reusable_instance_ready s hp r ->root_known_empty s(table_address r) ->mapped s ->has_word s(strlit "t")(table_address r) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\truncate_row t hp r.
Proof.
intros (Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape) Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z & _)|(_ & root & tag & Index & _)];[exact Z|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
assert(Post:globals t=globals s /\exists frontier idx rest,linked_row_at t r(n2w 1)frontier(fun j=>j=idx)(fun _=>n2w(table_bytes r*8))rest idx).
{ destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold pool_balance in Bal;change(w2n next=1)in Bal;rewrite <-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:table_contents s hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(fresh_first_linked_set s t r hp value ret Fresh Empty M T V Run)as(G & L);split;[exact G|do 3 eexists;exact L].
- assert(Pool':free_node_pool s(table_address r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H & U & A & Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j [B _];split;[exact B|tauto]. }
destruct(recycled_empty_set s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx) M T V Empty Run)as(G & L);split;[exact G|do 3 eexists;exact L]. }
destruct Post as(G & frontier & idx & rest & L);split;[exact G|split].
- split;[exact Base|split;[exact Width|split;[exact Wide|eapply linked_contents;[exact Min|exact Ak|exact An|exact Ao|exact End| |exact L];reflexivity]]].
- right;do 6 eexists;split;[|exact L];reflexivity.
Qed.
End QwG.

Module QPo.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Import QaTu QaYS.
Lemma linked_ready_from_row {F}(s:state 64 F)r pos next live tag root:
let a:=table_arrays_at r in linked_row_at s r pos next live tag [] root ->
linked_ready s(table_address r)(array_keys a)(array_nodes a)(array_order a)(table_bytes r)(table_stride r)(array_capacity a)pos next.
Proof.
intros a(Lay & Head & Pool & Balance & Nx & Bound & Journal & Part & Prefix).
split;[exact(conj Lay Head)|exists root,live,tag;split;[exact(conj(conj(proj1 Journal)(conj Part Prefix)) Journal)|exact Bound]].
Qed.
Lemma linked_ready_to_row {F}(s:state 64 F)r pos next:
let a:=table_arrays_at r in
linked_ready s(table_address r)(array_keys a)(array_nodes a)(array_order a)(table_bytes r)(table_stride r)(array_capacity a)pos next ->
pool_balance pos next [] ->0<w2n next<=array_capacity a ->
exists live tag root,linked_row_at s r pos next live tag [] root.
Proof.
intros a ((Lay & Head) & root & live & tag & ((Index & Part & Prefix) & Journal) & Bounds) Balance Nx.
exists live,tag,root;split;[exact Lay|split;[exact Head|split;[apply(fresh_empty_pool s _ _ _ _ _ live Head)|]]].
exact(conj Balance(conj Nx(conj Bounds(conj Journal(conj Part Prefix))))).
Qed.
End QPo.

Module QlT.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Import QPo QaTu Qa9a Qba1 QjO Qjz.
Definition relocated_row r keys nodes order:=
Build_table_instance(table_address r)(table_bytes r)(table_lanes r)
(Build_table_arrays keys nodes order(array_capacity(table_arrays_at r))).
Theorem growing_set_row {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let cap:=array_capacity a in let size:=table_bytes r in
reusable_instance_ready s hp r ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier=cap ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)key size ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab cap size (Base & Width & Wide & Min & Ak & An & Ao & End & Rep) Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(linked_ready_from_row s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold pool_balance in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,array_capacity,a;lia).
destruct(resident_linked_set s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)(table_lanes r)cap frontier value key ret Ready (proj1 Nx) AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)
as[Same|(ns & ord & New & ks' & ns' & ord' & stop & KCell & NCell & OCell & Aks & Ans & Aord & Hp & Stop & Top)].
- left;destruct(linked_ready_to_row t r pos frontier Same Bal Nx)as(l & g & rt & Link).
split;[exact(conj Base(conj Width(conj Wide(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n heap_limit)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite frame_slot_offset by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !frame_slot_offset by(rewrite ?frame_slot_offset by lia;lia);lia).
assert(Bal':pool_balance cnt next [])by(unfold pool_balance;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=array_capacity(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(linked_ready_to_row t q cnt next New Bal' Nx')as(l & g & rt & Link).
pose proof Link as(Lt & _);destruct Lt as(_ & _ & _ & _ & _ & _ & _ & (_ & Ks) & (_ & Ns) & _ & (_ & Os)).
change(gas_cell t tab 32=Word hp)in Ks;change(gas_cell t tab 40=Word ns)in Ns;change(gas_cell t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as <-;rewrite Ns in NCell;injection NCell as <-;rewrite Os in OCell;injection OCell as <-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split]].
+ split;[exact Base|split;[exact Width|split;[exact Wide|apply(linked_contents t q stop cnt next l g [] rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+ right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
End QlT.

Module QagP.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i.
Import Qaep Qsy.
Import QVr QBV QiW Qrs.
Import QfT QKC.
Theorem recycled_leaf_old_records {F} (s t:state 64 F) tab next successor frontier size stride keys nodes order pos cap value ret :
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab next frontier cap stride ->next<>n2w 0 ->valid_field s nodes next 0 successor ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros M T V H NZ Link B P Lay Run;destruct(recycled_leaf_effect s t tab next successor frontier size stride keys nodes order pos cap value ret M T V H NZ Link B P Lay Run) as (_ & _ & _ & _ & Keep).
pose proof(proj1 Lay) as R;pose proof R as (Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off) by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64) with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w) by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(node_field_word nodes i(n2w off))) by(rewrite(bounded_node_field nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(compacted_node_separate tab nodes order cap i i pos off R I I ltac:(lia) Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros (k & In & Eq);apply D;exact(proj1(node_address_unique nodes order cap i next off k NR I B Small ltac:(cbn [List.In] in In;lia) Eq)).
- intros j Earlier;assert(J:w2n j<=cap) by lia.
assert(Adr:w2n(order_slot order j)=w2n order+w2n j*8) by exact(order_slot_unsigned _ _ _ OR J).
assert(A:w2n nodes<=w2n(order_slot order j)) by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+ intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k R B B J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
+ intro Eq;apply(f_equal w2n) in Eq;rewrite Adr,(order_slot_unsigned _ pos _ OR ltac:(lia)) in Eq;lia.
Qed.
End QagP.

Module QafV.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Q3e QsT.
Import QfT QbrY QGM QYh.
Theorem recycled_internal_effect {F} (s t:state 64 F) tab nodes next successor bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 72 next ->next<>n2w 0 ->valid_field s nodes next 0 successor ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes next(n2w k))) /\forall a,memory t a=initialized_word internal_fields nodes next bit a
(if decide(a=(tab+n2w 72)%w) then Word successor else memory s a).
Proof.
intros C T Bit [D H] NZ Link Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocate_free_node_head entry z tab nodes next successor id C Ns Link eq_refl D H NZ Call) as (_ & Count).
destruct(allocate_free_node_result entry z tab next id eq_refl D H NZ Call) as (-> & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 72)%w) by(intro Eq;pose proof(proj1(offset_equal tab 40 72 ltac:(reflexivity) ltac:(reflexivity)) Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->);change(eval pre(table_arg 40)=Some v) in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")next) by apply bind_same.
assert(Dom:forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes next(n2w k))).
{ intros k In;change(memaddrs entry(node_field_word nodes next(n2w k)));rewrite <-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(node_field_word nodes next(n2w k))).
apply(initialize_node_domains internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init k In). }
destruct(initialize_node_contents internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init) as (-> & Mem).
split;[reflexivity|split;[exact Dom|intros a]];change(memory(last) a=initialized_word internal_fields nodes next bit a (if decide(a=(tab+n2w 72)%w) then Word successor else memory s a));rewrite Mem;change(memory stores a) with (memory z a).
destruct(decide(a=(tab+n2w 72)%w)) as [->|Ne];[unfold gas_cell in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End QafV.

Module QagQ.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Q3e QsT.
Import QbcB QBV QiW Qrs.
Import QfT Qsy QafV.
Theorem recycled_internal_frame {F} (s t:state 64 F) tab nodes order next successor cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 72 next ->next<>n2w 0 ->valid_field s nodes next 0 successor ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_link t nodes next 24 bit /\
(forall off,off<64 ->gas_cell t tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros Layout Next Code T Bit Head NZ Link Ns Run;pose proof Layout as (Lo & NR & OR).
destruct(recycled_internal_effect s t tab nodes next successor bit ret Code T Bit Head NZ Link Ns Run) as (Id & Dom & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 72)%w ->~internal_cells nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,initialized_word_elsewhere by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold node_link;rewrite Mem,checked_internal_field by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(offset_equal tab off 72 ltac:(change(off<18446744073709551616);lia) ltac:(reflexivity))) in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32) by(cbn [List.In] in In;lia).
exact(header_outside_nodes tab nodes cap next (n2w k) off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia]) ltac:(lia) Eq).
- split.
+ intros i off I Diff O;apply Keep.
* intro Eq;apply (header_outside_nodes tab nodes cap i (n2w off) 72 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia]) ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(node_address_unique nodes order cap i next off k NR I Next O ltac:(cbn [List.In] in In;lia) Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ OR J) in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 72:word 64)) with 72 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k Layout Next Next J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
Qed.
End QagQ.

Module QcOa.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZs QEC QUG QjW QSs QSi.
Import QauB QcN7 QPA Q1B QavM.
Import QafV QagQ.
Theorem linked_available_internal_insert {F} (s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->leaf_table_slot s tab 56 root ->
rollback_tree s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
(unused_node_header s tab ni(n2w cap) \/ (leaf_table_slot s tab 72 ni /\ exists successor,valid_field s nodes ni 0 successor)) ->code s=guest_table ->has_word s(strlit "d")d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ lookup_word(memory s)nodes i 16=j) ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;destruct Head as [H|(H & successor & Link)].
- apply(unused_internal_domains entry z tab nodes ni (n2w cap) d id Code eq_refl eq_refl H Ix Ns Call);cbn [List.In];intuition congruence.
- destruct(recycled_internal_effect entry z tab nodes ni successor d id Code eq_refl eq_refl H IZ Link Ns Call) as (_ & D & _);apply D;cbn [List.In];intuition congruence. }
assert(Effects:id=ValWord ni /\ node_link z nodes ni 24 d /\
(forall off,off<64 ->gas_cell z tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>ni ->off<32 ->memory z(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory z(order_slot order j)=memory s(order_slot order j))).
{ destruct Head as [H|(H & successor & Link)].
- exact(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl H Ns Call).
- exact(recycled_internal_frame entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl H IZ Link Ns Call). }
destruct Effects as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(linked_journal_table fin tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)).
apply(general_splice_linked pre fin tab nodes order keys size stride cap root count ni nl n p d live tag ret Lay).
- destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell].
- exact Tr.
- exact(relocated_journal_parents s (memory pre) nodes nodes root bits live tag Links (proj1 Tree) Top Field).
- exact BL.
- exact Dist.
- exact IZ.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- split;[exact Internal|rewrite Dom;apply Domain;auto].
- destruct TL as (Val & M);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact M].
- unfold node_word;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Ord.
- rewrite Dom;apply Domain;auto.
- rewrite Dom;apply Domain;auto.
- intros j J;destruct(Entries j J) as(i & E & Kind & Pos);exists i;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|].
split;[exact Kind|]. unfold lookup_word;destruct Kind as[(V & _)| ->].
+ rewrite(Field i 16 V eq_refl);exact Pos.
+ change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Pos.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.

Theorem linked_internal_insert {F} (s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->leaf_table_slot s tab 56 root ->
rollback_tree s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ lookup_word(memory s)nodes i 16=j) ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
exact(linked_available_internal_insert s t tab nodes order keys size stride cap root count ni nl n p d live tag ret
Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict (or_introl Head) Code Bit TL Ord Entries T L N P Run).
Qed.
End QcOa.

Module Qab1.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import QKC QagP QKO.
Import QcOa QPA QauB QavM Q1B.
Theorem recycled_pair_insert {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab next frontier cap stride ->valid_field s nodes next 0 successor ->
((successor=n2w 0 /\ ni=frontier) \/ (successor=ni /\ exists tail,valid_field s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni next)(inserted_tag tag ni next d bits).
Proof.
intros count bits Lay ((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items) Head Link Mode B BI Dist IZ Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links) as NZ.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(recycled_leaf_layout entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(recycled_leaf_effect entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Tag & E1 & Back & KeepHeader & _).
destruct(recycled_leaf_old_records entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap) \/ (leaf_table_slot pre tab 72 ni /\ exists tail,valid_field pre nodes ni 0 tail)).
{ destruct Mode as [(-> & ->)|(-> & tail & Val)].
- left;intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as (Read & D);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(linked_journal_table fin tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)).
apply(linked_available_internal_insert pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(KeepHeader 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root).
- exact Tr.
- exact(relocated_journal_parents s (memory pre) nodes nodes root bits live tag Links (proj1 Tree) (proj1(proj2 Tree)) Field).
- exact B.
- exact Dist.
- exact IZ.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- exact Alloc.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- apply bind_other;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(node_word z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
+ destruct(Items j Prior) as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold lookup_word;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold lookup_word,node_link in *;change(memory pre) with (memory z);rewrite Back;reflexivity.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qab1.

Module Q6t.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Definition second_node(frontier:word 64)(rest:list(word 64)):=match rest with []=>frontier|j::_=>j end.
Definition after_recycled_frontier(frontier:word 64)(rest:list(word 64)):=match rest with []=>(frontier+n2w 1)%w|_=>frontier end.
Lemma pool_node_domain {F}(s:state 64 F)r j:
let a:=table_arrays_at r in let tab:=table_address r in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
mapped s ->sourceBase<=w2n tab ->aligned 3 ns ->array_ranges tab ns ord cap ->w2n j<=cap ->memaddrs s(node_field_word ns j(n2w 0)).
Proof.
intros a tab ns ord cap M Low Align R B;pose proof(range_nodes_separated _ _ _ _ R)as Sep;destruct R as(Floor & NR & OR).
rewrite(proj2 M);apply heap_word_access.
- rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);lia.
- rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n heap_limit)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(node_field_word ns j(n2w 0))mod 8=0).
rewrite(bounded_node_field ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n j*32+0)with(w2n ns+(w2n j*4)*8)by lia;rewrite N.Div0.mod_add;exact Align.
Qed.
Theorem recycled_pair_from_pool {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab ns ord(splice_root p ni root)(n2w size)(pos+n2w 1)%w cap(inserted_live live ni i)(inserted_tag tag ni i d bits) /\
pool_balance(pos+n2w 1)%w(after_recycled_frontier frontier rest)(tl rest) /\w2n(after_recycled_frontier frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos (Lay & Head & (Free & ND & All & Link & More) & Bal & Nx & Bound & Linked & _) Sub Path Cut M T D V N P Run.
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead] Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:array_ranges tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_ & Nodes & End);change(w2n heap_limit)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold pool_balance in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((pool_head rest=n2w 0 /\ni=frontier) \/ (pool_head rest=ni /\exists tail,valid_field s ns ni 0 tail)) /\
w2n ni<=cap /\ni<>i /\ni<>n2w 0 /\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap /\frontier<>i /\frontier<>n2w 0 /\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ] Later];subst;destruct More as(JLink & Links);unfold ni,second_node;split.
+ right;split;[reflexivity|exists(pool_head rest);split;[exact JLink|exact(pool_node_domain s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+ split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode & IB & Dist & IZ & NotLive).
split;[exact(recycled_pair_insert s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(pool_head rest)frontier ni n p d live tag value ret Lay Linked Head L Mode ltac:(lia) IB Dist IZ Room Nz NotLive Dead Sub Path Cut M T D V N P Run)|].
assert(Inc:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite frame_slot_offset by lia;reflexivity).
unfold pool_balance;rewrite Inc;assert(E:(w2n pos+1=?0)=false)by(apply N.eqb_neq;lia);rewrite E;destruct rest as[|j rest].
- change(w2n frontier=2*w2n pos+1)in Bal;unfold after_recycled_frontier;rewrite frame_slot_offset by lia;unfold cap,array_capacity in *;cbn[tl length];lia.
- change(w2n frontier=2*w2n pos+N.of_nat(S(S(length rest))))in Bal;rewrite !Nat2N.inj_succ in Bal;change(w2n frontier=2*(w2n pos+1)+N.of_nat(length rest) /\w2n frontier<=cap);lia.
Qed.
End Q6t.

Module Qcwv.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import Q6t QagQ QafV.
Theorem recycled_internal_pool {F}(s t:state 64 F)r pos next i rest live bit ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord pos size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next live(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\insertion_table_layout t tab ks ns ord pos size stride cap /\
node_header t tab(pool_head rest)next cap stride /\free_node_pool t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head (Free & ND & All & Link & Tail) Max M T Bit Run.
inversion All as[|? ? [Ix Dead] Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
destruct(recycled_internal_frame s t tab ns ord i(pool_head rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id & Mark & Fields & Old & Orders).
destruct(recycled_internal_effect s t tab ns i(pool_head rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_ & _ & Mem).
pose proof(range_nodes_separated _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->gas_cell t tab off=if decide((tab+n2w off)%w=(tab+n2w 72)%w)then Word(pool_head rest)else gas_cell s tab off).
{ intros off Small;unfold gas_cell;rewrite Mem,initialized_word_elsewhere;[reflexivity|].
intros(k & In & Eq);exact(header_outside_nodes tab ns cap i(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity) Small Eq). }
assert(Slot:forall off w,off<88 ->off<>72 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Diff [D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply offset_equal in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:node_header t tab(pool_head rest)next cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- split;[rewrite Dom;exact(proj1 Free)|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB & JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(pool_links_frame s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End Qcwv.

Module Qcww.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import Q6t QagQ QafV.
Import QbcB.
Lemma unused_internal_pool {F}(s t:state 64 F)r pos next live bit ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\insertion_table_layout t tab ks ns ord pos size stride cap /\
node_header t tab(n2w 0)(next+n2w 1)%w cap stride /\free_node_pool t tab ns(next+n2w 1)%w live [].
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
assert(U:unused_node_header s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_ & N & End);change(w2n heap_limit)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(unused_internal_words s t tab ns next(n2w cap)bit ret(proj1 M) T Bit U ltac:(now rewrite C) Ns Run)as(Id & Mem).
pose proof(range_nodes_separated _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->gas_cell t tab off=if decide((tab+n2w off)%w=(tab+n2w 64)%w)then Word(next+n2w 1)%w else gas_cell s tab off).
{ intros off Small;unfold gas_cell;rewrite Mem,initialized_word_elsewhere;[reflexivity|].
intros(k & In & Eq);exact(header_outside_nodes tab ns cap next(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity) Small Eq). }
assert(Slot:forall off w,off<88 ->off<>64 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Diff [D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply offset_equal in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:node_header t tab(n2w 0)(next+n2w 1)%w cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- apply Slot;[lia|discriminate|apply Head;auto].
- split;[rewrite Dom;exact(proj1(Head 64 next ltac:(auto)))|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[constructor|split;constructor]].
Qed.
End Qcww.

Module QcOb.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import Q6t Qb9A QUF QSO.
Theorem relink_pool {F}(s t:state 64 F)r count next live slots ni nl n p ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord count size stride cap ->node_header s tab(pool_head slots)next cap stride ->
free_node_pool s tab ns next live slots ->w2n next<=cap+1 ->
live ni ->live nl ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
insertion_table_layout t tab ks ns ord count size stride cap /\node_header t tab(pool_head slots)next cap stride /\free_node_pool t tab ns next live slots.
Proof.
intros a tab ks ns ord size stride cap Layout Head (Free & ND & All & Links) Max Li Ll Ln Bi Bl Bn Bp T I L N P Run.
pose proof Layout as(R & KF & KN & Pos & W & Len & Str & Key & Ns & Count & Ord);pose proof R as(HR & NR & OR).
assert(Read:eval s(table_arg 40)=Some(ValWord ns))by(exact(header_read_at s tab 40 ns T (proj1 Ns)(proj2 Ns))).
pose proof(range_nodes_separated _ _ _ _ R)as Sep.
assert(Slot:forall off w,off+8<=88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Diff [D V];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
assert(Dist:(tab+n2w off)%w<>(tab+n2w 56)%w)by(intro E;apply offset_equal in E;[lia|change(off<18446744073709551616);lia|reflexivity]).
assert(Away:Quq.outside_array (tab+n2w off)%w ns((cap+1)*32))by(left;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia).
unfold gas_cell;rewrite(relink_outside_regions s t tab ns ord cap ni nl n p ret (tab+n2w off)%w R Dist Away Bi Bl Bn Bp T Read I L N P Run);exact V. }
assert(H:node_header t tab(pool_head slots)next cap stride).
{ intros off v Case;apply Slot;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|exact(Head off v Case)]. }
split;[unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]].
split;[apply H;left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(pool_links_frame s t ns slots Links);intros j J;rewrite Forall_forall in All;destruct(All j J)as(JB & Dead);assert(BJ:w2n j<=cap)by lia.
destruct(insertion_relink_values s t tab ns ni nl n p ret T Read I L N P Run (node_field_word ns j(n2w 0)))as[Same|(v & Val & In)];[exact Same|exfalso].
assert(Hdr:(tab+n2w 56)%w<>node_field_word ns j(n2w 0))by(exact(header_outside_nodes tab ns cap j(n2w 0)56 Sep BJ eq_refl eq_refl)).
unfold relink_word_pairs in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with node_field_word _ ?i (n2w ?k)=_=>destruct(node_address_unique ns ord cap i j k 0 NR ltac:(assumption) BJ ltac:(reflexivity) ltac:(reflexivity) Eq)as[EI EO];first[discriminate EO|subst j;contradiction]end.
Qed.
End QcOb.

Module QcOc.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import Q6t Qcwv Qcww.
Lemma weaken_pool_live {F}(s:state 64 F)tab ns next live more slots:
free_node_pool s tab ns next live slots ->(forall j,more j ->live j) ->free_node_pool s tab ns next more slots.
Proof. intros(H & U & All & Links) Sub;split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros j(B & Dead);split;[exact B|auto]. Qed.
Theorem available_internal_pool {F}(s t:state 64 F)r count frontier live nl rest d ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in let ni:=second_node frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord count size stride cap ->
node_header s tab(pool_head rest)frontier cap stride ->free_node_pool s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\insertion_table_layout t tab ks ns ord count size stride cap /\
node_header t tab(pool_head(tl rest))(after_recycled_frontier frontier rest)cap stride /\
free_node_pool t tab ns(after_recycled_frontier frontier rest)(inserted_live live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni Low Al Layout Head Pool Max M T D Run;destruct rest as[|j tail].
- exact(unused_internal_pool s t r count frontier (inserted_live live ni nl) d ret Layout Head Max M T D Run).
- destruct(recycled_internal_pool s t r count frontier j tail (fun i=>live i \/i=nl)d ret Low Al Layout Head Pool Max M T D Run)as(Id & Lay & H & New).
split;[exact Id|split;[exact Lay|split;[exact H|]]];apply(weaken_pool_live t tab ns frontier _ _ tail New).
unfold ni,second_node,inserted_live;tauto.
Qed.
End QcOc.

Module QbpF.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import Q6t Qcwv Qcww.
Import QLn QcOb QcOc.
Theorem insertion_internal_pool {F}(s t:state 64 F)r count frontier live nl rest n p d ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in let ni:=second_node frontier rest in let next:=after_recycled_frontier frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord count size stride cap ->
node_header s tab(pool_head rest)frontier cap stride ->free_node_pool s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
insertion_table_layout t tab ks ns ord count size stride cap /\node_header t tab(pool_head(tl rest))next cap stride /\
free_node_pool t tab ns next(inserted_live live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(available_internal_pool entry z r count frontier live nl rest d id Low Al Layout Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool) Max M eq_refl eq_refl Call)as(-> & Lay & H & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns next (inserted_live live ni nl)(tl rest))by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Ip:has_word pre(strlit "ni")ni)by(apply bind_same).
assert(Lp:has_word pre(strlit "nl")nl)by(apply bind_other;[discriminate|exact L]).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Z:inserted_live live ni nl ni)by(right;left;reflexivity).
assert(Y:inserted_live live ni nl nl)by(right;right;reflexivity).
assert(X:inserted_live live ni nl n)by(left;exact Ln).
destruct(relink_pool pre fin r count next (inserted_live live ni nl)(tl rest) ni nl n p ret Lay H PoolPre Max' Z Y X BI BL BN BP Tp Ip Lp Np Pp Tail)as(Lt & Ht & End).
split;[exact Lt|split;[exact Ht|exact(pool_memory_frame fin (leave_local s fin (strlit "ni")) tab ns next (inserted_live live ni nl)(tl rest) eq_refl eq_refl End)]].
Qed.
End QbpF.

Module Qbnc.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import Q6t QagP.
Theorem recycled_leaf_pool {F}(s t:state 64 F)r pos next i rest live value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord pos size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next live(i::rest) ->
w2n next<=cap ->w2n pos<cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\insertion_table_layout t tab ks ns ord(pos+n2w 1)%w size stride cap /\
node_header t tab(pool_head rest)next cap stride /\free_node_pool t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head (Free & ND & All & Link & Tail) Max Pos M T V Run.
inversion All as[|? ? [Ix Dead] Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al(proj1 Layout)B)]).
destruct(recycled_leaf_layout s t tab i(pool_head rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Id & G & H & Lay).
destruct(recycled_leaf_old_records s t tab i(pool_head rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Old & _).
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|]]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB & JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(pool_links_frame s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End Qbnc.

Module QagA.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import QLn QbpF Qbnc Q6t.
Theorem recycled_pair_layout {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
insertion_table_layout t tab(array_keys a)ns ord(pos+n2w 1)%w size(table_stride r)cap /\
node_header t tab(pool_head(tl rest))(after_recycled_frontier frontier rest)cap(table_stride r) /\
free_node_pool t tab ns(after_recycled_frontier frontier rest)(inserted_live live ni i)(tl rest) /\
linked_journal_table t tab ns ord(splice_root p ni root)(n2w size)(pos+n2w 1)%w cap(inserted_live live ni i)(inserted_tag tag ni i d bits) /\
pool_balance(pos+n2w 1)%w(after_recycled_frontier frontier rest)(tl rest) /\w2n(after_recycled_frontier frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(recycled_pair_from_pool s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal & Balance & NewMax).
destruct Row as(Lay & Head & Pool & Bal & Nx & Bound & Linked & _).
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _] Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _] _];subst;unfold ni,second_node;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(recycled_leaf_pool entry z r pos frontier i rest live value id Low Al Lay Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> & G & Lz & Hz & Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(mapped_preserved _ entry _ _ Call M)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Ip:has_word pre(strlit "nl")i)by(apply bind_same).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
change(w2n(after_recycled_frontier frontier rest)<=cap)in NewMax.
assert(Fit:w2n(after_recycled_frontier frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
destruct(insertion_internal_pool pre fin r (pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail)as(Lt & Ht & Pt).
split;[exact Lt|split;[exact Ht|split;[exact(pool_memory_frame fin (leave_local s fin (strlit "nl")) tab ns (after_recycled_frontier frontier rest)(inserted_live live ni i)(tl rest) eq_refl eq_refl Pt)|exact(conj Journal(conj Balance NewMax))]]].
Qed.
End QagA.

Module Qaha.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import QLn QbpF Qbnc Q6t.
Import QagA.
Lemma inserted_live_below {F}(s:state 64 F)r pos frontier live tag i rest root:
let ni:=second_node frontier rest in let next:=after_recycled_frontier frontier rest in
linked_row_at s r pos frontier live tag(i::rest)root ->
0<w2n next /\forall j,inserted_live live ni i j ->0<w2n j<w2n next.
Proof.
intros ni next (Layout & Head & Pool & Bal & Nx & Bound & _).
destruct Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _] Tail];subst.
pose proof Layout as((_ & _ & Lim) & _);change(w2n heap_limit)with 2952790016 in Lim.
set(cap:=array_capacity(table_arrays_at r))in *.
assert(Fit:w2n frontier+1<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct rest as[|k tail].
- unfold next,after_recycled_frontier;rewrite frame_slot_offset by exact Fit;unfold ni,second_node.
split;[lia|intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia]].
- inversion Tail as[|? ? [K _] Rem];subst;unfold next,after_recycled_frontier,ni,second_node;split;[lia|intros j[J|[->| ->]];auto].
Qed.
End Qaha.

Module Qaip.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i.
Import Qaep Qsy.
Import alignment.
Import QadU QVr QVG Qjo Qib Qjx.
Import QGM.
Theorem recycled_leaf_bits {F} (s t:state 64 F) tab next frontier size stride keys nodes order pos cap value key ret :
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab next frontier cap stride ->next<>n2w 0 -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->key_bit t(slot_address keys next stride)bit=key_bit s key bit /\
forall old,old<>next ->w2n old<=cap ->key_bit t(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head NZ Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 next (or_introl eq_refl))as(Fd & Fv).
destruct(allocate_free_node_result entry z tab next id eq_refl Fd Fv NZ Node)as(-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:has_word pre(strlit "key")key) by(apply bind_other;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 72)%w ->loaded_byte pre a=loaded_byte s a).
{ intros a Safe;change(loaded_byte z a=loaded_byte entry a);unfold loaded_byte,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node) as (Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(constructed_leaf_bits pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp
(bind_same _ _ _) Kp SR Sep Vp (next_leaf_layout _ _ _ _ _ _ _ _ _ _ LayoutP Ix) Width Tail bit B) as (New & Prior).
set(j:=w2n bit/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(key_bit fin(slot_address keys next stride)bit=key_bit s key bit);rewrite New;unfold key_bit;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes) by nia.
change(key_bit fin(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold key_bit;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j) by(unfold a;apply slot_lane_value;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 72)%w) in Eq;rewrite(frame_slot_offset tab 72 ltac:(pose proof(w2n_lt keys);lia)) in Eq;lia.
Qed.
End Qaip.

Module QahT.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i.
Import QsT QGM QbrY QfT.
Import QVr Qsy QJg Qaep.
Import Qcje.
Theorem recycled_leaf_write_exclusions {F} (s t:state 64 F) tab free next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride -> free<>n2w 0 -> w2n free<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n free*stride \/ w2n keys+w2n free*stride+size<=w2n a) ->~internal_cells nodes free a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

destruct(Head 72 free (or_introl eq_refl)) as (Fd & Fv).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node) as (-> & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>72 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap free LayoutP Ix) as Ready.
intros a Away Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(constructed_leaf_outside_writes pre fin tab free size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail a Away Out E D).
Qed.
End QahT.

Module Qaiq.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Qjx Q4F QkG Qjo QadU QVG Qaa6 QUn QacL QYM QCq Q2m QXJ.
Import QcF QahO QsI QsT QZT Qag7 QeQ QahP Qahv.
Import Qaip QagP QahT QKC.
Theorem recycled_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab nl frontier cap stride ->nl<>n2w 0 ->valid_field s nodes nl 0 successor ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);unfold separated_query,key_above_table in Above;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj1(separated_byte_addresses tab nodes order cap key size Ranges Above SR j J))as Where.
rewrite Eq,frame_slot_offset in Where by(pose proof(w2n_lt keys);lia);destruct Ranges as(Floor & _);lia. }
pose proof(recycled_leaf_bits s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep
H72
M T V Head NZ B Pos Lay Run) as Copy.
destruct(recycled_leaf_old_records s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run) as (Keep & _).
pose proof Tree as (O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:rollback_tree t nodes root bits cap live tag).
{ apply(rollback_tree_transfer s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag) by(intros i b L I;unfold node_word;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(move_split_key_facts s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr) Sub Cut Links Old Facts)|].
assert(Qsame:key_bit t key d=key_bit s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(separated_byte_addresses tab nodes order cap key size Ranges Above SR j J)as(Loc & (Hdr & Node) & Ord).
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
apply(recycled_leaf_write_exclusions s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
rewrite N.mul_add_distr_r,N.mul_1_l in Room;destruct Loc as[Ge|Le];[right|left];clear -Ge Room Prod Width || clear -Le Low;lia.
- intros(off & In & Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qaiq.

Module Qair.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ QacM.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Qjx Q4F QkG Qjo QadU QVG Qaa6 QUn QacL QYM QCq Q2m QXJ.
Import Qib QafV QagQ.
Definition away_from_recycled tab nodes cap cell:=away_from_links tab nodes cap cell /\cell<>(tab+n2w 72)%w.
Lemma stored_recycled_away tab nodes order cap a:array_ranges tab nodes order cap ->
w2n tab+88<=w2n a ->w2n a<w2n nodes ->away_from_recycled tab nodes cap(byte_align a).
Proof.
intros R Lo Hi;split;[exact(key_byte_away _ _ _ _ _ R Lo Hi)|intro E;apply(f_equal w2n)in E].
assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
rewrite Lane,(frame_slot_offset tab 72 ltac:(pose proof(w2n_lt a);lia))in E;lia.
Qed.
Lemma query_recycled_away tab nodes order cap key size j:
array_ranges tab nodes order cap ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->j<size ->
away_from_recycled tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(separated_byte_addresses tab nodes order cap key size R S Fit j J)as(Loc & Away & _).
split;[exact Away|intro E;rewrite E,frame_slot_offset in Loc by(destruct R as(Floor & _);pose proof(w2n_lt nodes);lia);destruct R as(Floor & _);lia].
Qed.
Lemma recycled_internal_bytes {F}(s t:state 64 F)tab nodes i successor cap bit ret:
w2n i<=cap ->code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 72 i ->i<>n2w 0 ->valid_field s nodes i 0 successor ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall a,away_from_recycled tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof.
intros B Code T Bit Head NZ Link Ns Run a ((_ & Nodes) & No72).
destruct(recycled_internal_effect s t tab nodes i successor bit ret Code T Bit Head NZ Link Ns Run)as(_ & _ & Mem).
apply(frame_byte_from_cell _ _ _ _ _ Run);rewrite Mem,initialized_word_elsewhere.
- destruct(decide _);congruence.
- intros(off & In & Eq);apply(Nodes i off B ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
End Qair.

Module Qais.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ QacM.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Qjx Q4F QkG Qjo QadU QVG Qaa6 QUn QacL QYM QCq Q2m QXJ.
Import Qair QafV QagQ.
Theorem recycled_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
leaf_table_slot s tab 72 ni ->valid_field s nodes ni 0 successor ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout (Root & Tree & TL & Back & Entries) NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict (Facts & Query & NewBit & Earlier) Room Width Above SR Head Link Code Bit T L N P K Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;destruct(recycled_internal_effect entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_ & Dom & _);apply Dom;cbn[List.In];intuition congruence. }
destruct(recycled_internal_frame entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call) as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:initialized_split pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as (Val & DomL);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count) in J;destruct(Entries j J) as (v & E & Valid);exists v;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(recycled_internal_bytes entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call) as Bytes.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(W:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits) by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit pre(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;change(key_bit pre) with (key_bit z);unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(stored_recycled_away _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag) by(intros i b V H;unfold node_word;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(move_split_key_facts s pre nodes nodes bits live tag stored stored n witness d side (proj1 Tree)(proj1 Tr) Sub BoundD Links ltac:(intros;apply Stable;auto) Facts) as (Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness) by(exact(proj1(transport_descendant pre pre nodes nodes bits live tag (proj1 Tr) n witness ltac:(unfold link_frame;intros;reflexivity) Located Sub))).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored).
apply(publish_separated_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(query_recycled_away tab nodes order cap key size (w2n d/8) Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(key_bit pre(stored nl)q=key_bit pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q (Bounds witness Witness) ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact K].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qais.

Module Qait.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ QacM.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Qjx Q4F QkG Qjo QadU QVG Qaa6 QUn QacL QYM QCq Q2m QXJ.
Import Qac2 Qais.
Theorem available_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(unused_node_header s tab ni(n2w cap) \/(leaf_table_slot s tab 72 ni /\exists successor,valid_field s nodes ni 0 successor)) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head & succ & Next)].
- exact(fresh_internal_routed s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(recycled_internal_routed s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
Qed.
End Qait.

Module Qahb.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ QacM.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.
Import Qac2 Q4F Qjo Qjx QUn QCq.
Import Qaiq Qait QKO QagP QKC.
Theorem recycled_pair_routed {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab next frontier cap stride ->valid_field s nodes next 0 successor ->
((successor=n2w 0 /\ni=frontier) \/(successor=ni /\exists tail,valid_field s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(recycled_leaf_layout entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(recycled_leaf_effect entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Tag & E1 & Back & KeepHeader & _).
destruct(recycled_leaf_old_records entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap) \/ (leaf_table_slot pre tab 72 ni /\ exists tail,valid_field pre nodes ni 0 tail)).
{ destruct Mode as [(-> & ->)|(-> & tail & Val)].
- left;intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as (Read & D);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(recycled_leaf_key_facts entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value (ValWord next) Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(available_internal_routed pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.
End Qahb.

Module Qaia.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import QcOa QPA QauB QavM Q1B.
Theorem linked_pair_insert {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next n p d live tag value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni next)(inserted_tag tag ni next d bits).
Proof.
intros ni count bits Lay ((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items) Head Room Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links) as NZ.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(linked_journal_table fin tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)).
apply(linked_internal_insert pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root).
- exact Tr.
- exact(relocated_journal_parents s (memory pre) nodes nodes root bits live tag Links (proj1 Tree) (proj1(proj2 Tree)) Field).
- exact B.
- intro Eq;rewrite Eq in IS;lia.
- intro Eq;rewrite Eq in IS;change(0=w2n next+1) in IS;lia.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- exact Alloc.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- apply bind_other;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(node_word z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
+ destruct(Items j Prior) as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold lookup_word;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold lookup_word,node_link in *;change(memory pre) with (memory z);rewrite Back;reflexivity.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qaia.

Module Qaib.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import Q4F Q6t QagA Qaha Qahb QeQ Qact Qjx Qjo Q2m.
Import Qac3 Qaia QPo.
Theorem fresh_split_linked {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qjo.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w((ni+n2w 1)%w)(inserted_live live ni frontier)(inserted_tag tag ni frontier d bits)[](splice_root p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos (Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix) Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_ & NR & OR) & _);change(w2n heap_limit)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite frame_slot_offset by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite frame_slot_offset by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold pool_balance in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> & _)|(J & _)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(fresh_pair_layout s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret (conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt & Ht).
pose proof(linked_pair_insert s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(fresh_pair_routed s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & Pt & St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite frame_slot_offset by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(fresh_empty_pool t tab ns (ni+n2w 1)%w cap (table_stride r) _ Ht)|split]]].
- unfold pool_balance;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End Qaib.

Module QagB.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import Q4F Q6t QagA Qaha Qahb QeQ Qact Qjx Qjo Q2m.
Theorem recycled_split_linked {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qjo.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w(after_recycled_frontier frontier rest)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl rest)(splice_root p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(recycled_pair_layout s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT & HT & PoolT & LinkedT & BalanceT & MaxT).
destruct(inserted_live_below s r pos frontier live tag i rest root Row)as(NxT & BoundT).
destruct Row as(Lay & Head & (Free & ND & All & Link & More) & Bal & Nx & Bound & Linked & Part & Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead] Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:array_ranges tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_ & Nodes & End);change(w2n heap_limit)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold pool_balance in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((pool_head rest=n2w 0 /\ni=frontier) \/ (pool_head rest=ni /\exists tail,valid_field s ns ni 0 tail)) /\
w2n ni<=cap /\ni<>i /\ni<>n2w 0 /\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap /\frontier<>i /\frontier<>n2w 0 /\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ] Later];subst;destruct More as(JLink & Links);unfold ni,second_node;split.
+ right;split;[reflexivity|exists(pool_head rest);split;[exact JLink|exact(pool_node_domain s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+ split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode & IB & Dist & IZ & NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(recycled_pair_routed s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(pool_head rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia) IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & PT & ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.
End QagB.

Module QNT.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import Q4F Q6t QagA Qaha Qahb QeQ Qact Qjx Qjo Q2m.
Import Qaib QagB.
Definition allocated_leaf(frontier:word 64)(slots:list(word 64)):=hd frontier slots.
Definition allocated_branch(frontier:word 64)(slots:list(word 64)):=match slots with []=>(frontier+n2w 1)%w|_::rest=>second_node frontier rest end.
Definition allocated_frontier(frontier:word 64)(slots:list(word 64)):=match slots with []=>((frontier+n2w 1)+n2w 1)%w|_::rest=>after_recycled_frontier frontier rest end.
Definition allocation_room(frontier:word 64)(slots:list(word 64))cap:=slots=[] ->w2n frontier+2<=cap.
Theorem nongrowing_split_linked {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qjo.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl(tl slots))(splice_root p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(fresh_split_linked s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row (Room eq_refl) Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(recycled_split_linked s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End QNT.

Module QahU.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN Qac QNA QGG QSg QVP.
Import Qact Q4F QCq Q2m Qjo QUn.
Import alignment.
Import Parameters.
Import QNT QAY QagB Q6t QvA Qar QaX.
Theorem searched_nongrowing_split {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists p,linked_row_at t r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl(tl slots))(splice_root p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:linked_row_at u r pos frontier live tag slots root).
{ apply(linked_row_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Fu:split_key_facts u ns bits live tag stored n leaf d side)by(change(split_key_facts(state_frame u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:key_bit u key d=Some side)by(change(key_bit(state_frame u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->key_bit u key q=key_bit u(stored leaf)q)by(change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
pose proof(nongrowing_split_linked u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(linked_row_memory_frame fin t);[exact(eq_sym(f_equal (@memory 64 F)Final))|exact(eq_sym(f_equal (@memaddrs 64 F)Final))|exact(eq_sym(f_equal (@be 64 F)Final))|exact Post].
Qed.
End QahU.

Module QagR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Import QbI QkU Qjx Qjo Qib Q2m.
Import alignment.
Import QXJ QaJh QaJi QaJj QPA Qoa Qagz QavM Qax4 Qab0 QCq QJX QcV Qjm.
Import QLn QAY QaJk.
Import QFn Qia Q8W Q1t Qb2A Qa8Y QcU Qa1k QKi Qaw Qcg.
Theorem overwrite_linked_row {F}(s t:state 64 F)r pos next live tag slots root idx value ret:
let size:=table_bytes r in let tab:=table_address r in let a:=table_arrays_at r in let nodes:=array_nodes a in let cap:=array_capacity a in
linked_row_at s r pos next live tag slots root ->live idx ->tag idx=n2w(size*8) ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r pos next live tag slots root /\writes_within(instance_cell r)(memory s)(memory t).
Proof.
intros size tab a nodes cap(Layout & Head & Pool & Bal & Nx & Bound & Linked & Part & Pref) Li Leaf T I V Run.
set(ks:=array_keys a);set(ord:=array_order a);set(stride:=table_stride r).
change(insertion_table_layout s tab ks nodes ord pos size stride cap)in Layout.
pose proof Layout as(Ranges & Low & Room & P & W & Len & Str & Keys & Ns & Count & Order).
assert(B:w2n idx<=cap)by(pose proof(Bound idx Li);change(0<w2n next<=cap)in Nx;lia).
pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run)as(Dom & Mem).
assert(Sep:=range_nodes_separated _ _ _ _ Ranges).
assert(Keep:forall off v,off<88 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v Fit(D & Cell);split;[now rewrite Dom|unfold gas_cell;rewrite Mem;[exact Cell|exact(header_outside_nodes tab nodes cap idx(n2w 8) off Sep B ltac:(reflexivity)Fit)]]. }
pose proof(update_existing_routed s t tab ks nodes ord root size stride pos cap live tag idx value ret (conj(proj1 Linked)(conj Part Pref))Low Room W Li Leaf T I V Run)as(_ & Part' & Pref').
pose proof(update_existing_linked s t tab nodes ord root(n2w size)pos cap live tag idx value ret Linked Li ltac:(rewrite word_mul_n2w;exact Leaf)T I V Run)as Tree.
split.
- split.
+ change(insertion_table_layout t tab ks nodes ord pos size stride cap);unfold insertion_table_layout;repeat first[assumption|solve[eapply Keep;[lia|assumption]]|split;[apply Keep;[lia|assumption]|]|split;[assumption|]].
+ split.
* intros off v Cases;apply Keep;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head _ _ Cases)].
* split.
-- destruct Pool as(H & U & A & Links);split;[apply Keep;[lia|exact H]|split;[exact U|split;[exact A|apply(pool_links_frame s t nodes slots Links)]]].
intros j J;rewrite Forall_forall in A;pose proof(proj1(A j J))as Valid;apply Mem;apply(pool_lane_distinct nodes cap j idx 8 (proj1(proj2 Sep)));[change(0<w2n next<=cap)in Nx;lia|exact B|left;reflexivity].
-- exact(conj Bal(conj Nx(conj Bound(conj Tree(conj Part' Pref'))))).
- intros addr Out;apply Mem;intros ->;apply Out;exists nodes,((cap+1)*32);split;[right;right;left;auto|].
unfold contained_word;rewrite(bounded_node_field nodes idx(n2w 8)cap(proj1(proj2 Sep)) B ltac:(reflexivity));change(w2n(n2w 8:word 64))with 8;lia.
Qed.
End QagR.

Module QOE.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import QUn.
Import QahU QNT QcU Q6t QAY QagR QvA Qar QaX.
Definition nongrowing_set_result {F}(s:state 64 F)r pos frontier live tag slots root:=
linked_row_at s r pos frontier live tag slots root \/
let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in exists p d,linked_row_at s r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d(n2w(table_bytes r)*n2w 8)%w)(tl(tl slots))(splice_root p ni root).
Theorem nongrowing_comparison {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->nongrowing_set_result t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
assert(Ru:linked_row_at pre r pos frontier live tag slots root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(overwrite_linked_row pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag) Tu Iu Vu Up))as Post.
apply(linked_row_memory_frame fin t);[exact(f_equal (@memory 64 F)Frame)|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
assert(Ru:linked_row_at pre r pos frontier live tag slots root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as [[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(searched_nongrowing_split pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p & Post).
exists p,d;apply(linked_row_memory_frame fin t);[exact(f_equal (@memory 64 F)Frame)|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|exact Post].
Qed.
End QOE.

Module QOP.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import QUn.
Import QOE QNT QcU QAY Q6t QvA Qar QaX.
Lemma nongrowing_result_frame {F}(s t:state 64 F)r pos frontier live tag slots root:
state_frame t=state_frame s ->nongrowing_set_result s r pos frontier live tag slots root ->nongrowing_set_result t r pos frontier live tag slots root.
Proof.
intros Fr [Old|(p & d & New)].
- left;exact(linked_row_memory_frame s t _ _ _ _ _ _ _ (f_equal (@memory 64 F)Fr)(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)Old).
- right;exists p,d;exact(linked_row_memory_frame s t _ _ _ _ _ _ _ (f_equal (@memory 64 F)Fr)(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)New).
Qed.
Theorem public_nongrowing_set {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
nongrowing_set_result t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
apply(nongrowing_result_frame last);[reflexivity|].
apply(nongrowing_comparison st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(linked_row_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row].
- exact Room.
- exact Above.
- exact SR.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QOP.

Module QbvT.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QahT Quq Qam.
Theorem recycled_leaf_segment {F}(s t:state 64 F) tab i next size stride ks ns ord pos cap value ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab i next cap stride -> i<>n2w 0 -> w2n i<=cap -> w2n pos<cap ->
insertion_table_layout s tab ks ns ord pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->
contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Nz Ix P Layout Call base bytes cell (HT & KS & NS & OS) (Lo & Hi).
unfold segment_apart in HT,KS,NS,OS;pose proof Layout as((HR & NR & OR) & KL & KR & Pos & Width & _).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ns);lia);lia. }
apply(recycled_leaf_write_exclusions s t tab i next size stride ks ns ord pos cap value ret M T V Head Nz Ix P Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(outside_array_excludes_node tab ns ord cap i cell (proj1 Layout) Ix);unfold outside_array;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(order_slot_unsigned ord pos cap OR ltac:(lia))in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End QbvT.

Module Qddo.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import Q6t QagQ QafV.
Import Qam QbcB Quq.
Lemma unused_internal_segment {F}(s t:state 64 F)r pos next bit ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
assert(U:unused_node_header s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_ & N & End);change(w2n heap_limit)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(unused_internal_words s t tab ns next(n2w cap)bit ret(proj1 M) T Bit U ltac:(now rewrite C) Ns Run)as(Id & Mem).
intros base bytes cell (HT & KS & NS & OS) (Lo & Hi);unfold segment_apart in HT,NS.
rewrite Mem,initialized_word_elsewhere.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(destruct R as(H & _);pose proof(w2n_lt ns);lia);destruct R as(H & _);lia|reflexivity].
- apply(outside_array_excludes_node tab ns ord cap next cell R B);unfold outside_array;lia.
Qed.
Theorem recycled_internal_segment {F}(s t:state 64 F)r pos next i rest live bit ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord pos size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next live(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head (Free & ND & All & Link & Tail) Max M T Bit Run.
inversion All as[|? ? [Ix Dead] Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
destruct(recycled_internal_frame s t tab ns ord i(pool_head rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id & Mark & Fields & Old & Orders).
destruct(recycled_internal_effect s t tab ns i(pool_head rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_ & _ & Mem).
intros base bytes cell (HT & KS & NS & OS) (Lo & Hi);unfold segment_apart in HT,NS.
rewrite Mem,initialized_word_elsewhere.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(destruct R as(H & _);pose proof(w2n_lt ns);lia);destruct R as(H & _);lia|reflexivity].
- apply(outside_array_excludes_node tab ns ord cap i cell R B);unfold outside_array;lia.
Qed.
End Qddo.

Module QbvU.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import Q6t Qcwv Qcww.
Import QLn QcOb QcOc.
Import Qam Qb9A Qddo.
Theorem insertion_internal_segment {F}(s t:state 64 F)r count frontier live nl rest n p d ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in let ni:=second_node frontier rest in let next:=after_recycled_frontier frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord count size stride cap ->
node_header s tab(pool_head rest)frontier cap stride ->free_node_pool s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(available_internal_pool entry z r count frontier live nl rest d id Low Al Layout Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool) Max M eq_refl eq_refl Call)as(-> & Lay & H & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns next (inserted_live live ni nl)(tl rest))by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Ip:has_word pre(strlit "ni")ni)by(apply bind_same).
assert(Lp:has_word pre(strlit "nl")nl)by(apply bind_other;[discriminate|exact L]).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
intros base bytes cell Apart Own.
transitivity(memory pre cell).
- pose proof Lay as(R & _ & _ & _ & _ & _ & _ & _ & Ns & _).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns))by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
destruct Apart as(HT & _ & NS & _);destruct Own as(Lo & Hi);unfold segment_apart in HT,NS.
assert(Root:cell<>(tab+n2w 56)%w).
{ intro Eq;apply(f_equal w2n)in Eq;change(array_ranges tab ns ord cap)in R;destruct R as(HR & _);rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ns);lia);lia. }
assert(Area:Quq.outside_array cell ns((cap+1)*32))by(unfold Quq.outside_array;lia).
exact(relink_outside_regions pre fin tab ns ord cap ni nl n p ret cell R Root Area BI BL BN BP Tp Read Ip Lp Np Pp Tail).
- change(memory z cell=memory entry cell);destruct rest as[|j tail].
+ exact(unused_internal_segment entry z r count frontier d _ Layout Head Max M eq_refl eq_refl Call base bytes cell Apart Own).
+ exact(recycled_internal_segment entry z r count frontier j tail (fun j=>live j \/j=nl)d _ Low Al Layout Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call base bytes cell Apart Own).
Qed.
End QbvU.

Module Qcwx.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import QLn QbpF Qbnc Q6t.
Import Qam QbvT QbvU.
Theorem recycled_pair_segment {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(recycled_pair_from_pool s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal & Balance & NewMax).
destruct Row as(Lay & Head & Pool & Bal & Nx & Bound & Linked & _).
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _] Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _] _];subst;unfold ni,second_node;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(recycled_leaf_pool entry z r pos frontier i rest live value id Low Al Lay Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> & G & Lz & Hz & Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(mapped_preserved _ entry _ _ Call M)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Ip:has_word pre(strlit "nl")i)by(apply bind_same).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
change(w2n(after_recycled_frontier frontier rest)<=cap)in NewMax.
assert(Fit:w2n(after_recycled_frontier frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(insertion_internal_segment pre fin r (pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(recycled_leaf_segment entry z tab i frontier size (table_stride r)(array_keys a) ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End Qcwx.

Module Qddp.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN Qac QNA QGG QSg QVP.
Import Qact Q4F QCq Q2m Qjo QUn.
Import alignment.
Import Parameters.
Import QAY QagB Q6t QvA Qar QaX.
Import Qcwx Qam.
Theorem searched_recycled_segment {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
separated_query tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:linked_row_at u r pos frontier live tag(i::rest)root).
{ apply(linked_row_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Fu:split_key_facts u ns bits live tag stored n leaf d side)by(change(split_key_facts(state_frame u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:key_bit u key d=Some side)by(change(key_bit(state_frame u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->key_bit u key q=key_bit u(stored leaf)q)by(change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite <-(f_equal (@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(recycled_pair_segment u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal (@memory 64 F)Fr:memory u=memory s).
Qed.
End Qddp.

Module Qddq.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import QUn.
Import QcU Q6t QAY QagR QvA Qar QaX.
Import Qddp Qia Qam.
Theorem recycled_comparison_segment {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,table_outside_segment base bytes tab(array_keys a)nodes order cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
assert(Ru:linked_row_at pre r pos frontier live tag(i::rest)root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(overwrite_linked_row pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag) Tu Iu Vu Up))as Writes.
intros base bytes cell (HT & KS & NS & OS) Own.
rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b & len & Seg & At);unfold contained_word in At,Own;unfold segment_apart in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in *;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
assert(Ru:linked_row_at pre r pos frontier live tag(i::rest)root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as [[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros base bytes cell Apart Own;rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin).
exact(searched_recycled_segment pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qddq.

Module Q41.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import QUn.
Import QcU QAY Q6t QvA Qar QaX.
Import Qddq Qam.
Theorem public_recycled_segment {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Above SR M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite <-(f_equal (@memory 64 F)F0:memory st0=memory s).
refine(recycled_comparison_segment st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(linked_row_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row].
- exact Above.
- exact SR.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Q41.

Module Qddr.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import Qpd.
Import QsT QagO Qi8.
Import QiW Qam Qcjf Quq.
Lemma fresh_first_arm_segment {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros base bytes cell (HT & KS & NS & OS) (Lo & Hi).
unfold segment_apart in HT,KS,NS,OS;pose proof Layout as((HR & NR & OR) & KL & KR & Pos & Width & _).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt nodes);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
apply(unused_leaf_write_exclusions entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell).
- destruct KS as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Ix);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(outside_array_excludes_node tab nodes order cap idx cell (proj1 Layout) Ix);unfold outside_array;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(order_slot_unsigned order pos cap OR Pos)in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
Theorem fresh_empty_set_segment {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
intros base bytes cell Apart Within;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(fresh_first_arm_segment st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R base bytes cell Apart Within).
Qed.
End Qddr.

Module Qdds.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QahT Quq Qam.
Theorem recycled_first_arm_segment {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Inside _] TailFree];subst.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(PoolEn:free_node_pool entry tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(recycled_first_leaf entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)
as(Id & G & Lay & H & New & B & Tag & Cell & Back & Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros base bytes cell (HT & KS & NS & OS) (Lo & Hi).
unfold segment_apart in HT,KS,NS,OS;pose proof Layout as((HR & NR & OR) & KL & KR & Pos & Width & _).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ns);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
apply(recycled_leaf_write_exclusions entry z tab i next size stride ks ns ord(n2w 0)cap value _ M eq_refl eq_refl Head Nz ltac:(lia) ltac:(change(0<cap);lia) Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(outside_array_excludes_node tab ns ord cap i cell (proj1 Layout) ltac:(lia));unfold outside_array;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(order_slot_unsigned ord(n2w 0)cap OR (N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End Qdds.

Module Qddt.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import Qdds Qam.
Theorem recycled_empty_set_segment {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->pool_balance(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab ks ns ord cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[res|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab i next cap stride)by(unfold node_header,gas_cell;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab ks ns ord(n2w 0)size stride cap)by(change(insertion_table_layout z tab ks ns ord(n2w 0)size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
assert(Pool0:free_node_pool st0 tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s st0 _ _ _ _ _ Mem Dom Pool)).
intros base bytes cell Away In;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(recycled_first_arm_segment st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max (mapped_preserved _ entry _ _ Call M) T0 V0 R base bytes cell Away In).
Qed.
End Qddt.

Module QJc.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Import Qddr Qddt Qam.
Theorem empty_set_preserves_segment {F}(s t:state 64 F)hp r value ret:
reusable_instance_ready s hp r ->root_known_empty s(table_address r) ->mapped s ->has_word s(strlit "t")(table_address r) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,let a:=table_arrays_at r in table_outside_segment base bytes (table_address r)(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros (Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape) Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z & _)|(_ & root & tag & Index & _)];[exact Z|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
intros base bytes cell a Apart Within;destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold pool_balance in Bal;change(w2n next=1)in Bal;rewrite <-(n2w_w2n next),Bal;reflexivity);subst next.
exact(fresh_empty_set_segment s t (table_address r)(n2w 1)(table_bytes r)(table_stride r)(array_keys a)(array_nodes a)(array_order a)(n2w 0)(array_capacity a)value ret M T V Empty Head(proj2 Nx) ltac:(change(0<array_capacity a);unfold a;lia) Lay Run base bytes cell Apart Within).
- assert(Pool':free_node_pool s(table_address r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H & U & A & Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j [B _];split;[exact B|tauto]. }
exact(recycled_empty_set_segment s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx) M T V Empty Run base bytes cell Apart Within).
Qed.
End QJc.

Module QL5.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import Qia QaH Qbh Qjm Qeh QaG.
Theorem runtime_segment_member {F}(s t:state 64 F)hp owns prefix r suffix:
let members:=prefix++r::suffix in
reusable_instance_group s hp owns members ->List.NoDup(map table_address members) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,table_outside_segment b n (table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word b n a ->memory t a=memory s a) ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r) ->
reusable_instance_group t hp owns members /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros members(Items & Pairs) Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:table_address r<>table_address q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address prefix)(map table_address suffix)(table_address r) Unique);rewrite <-map_app,Eq;apply in_map;exact InRest. }
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes q)_ Rep (N.le_refl _) Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(proj1(apart_as_segments _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(proj1(apart_as_segments _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End QL5.

Module QcOd.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN Qac QNA QGG QSg QVP.
Import Qact Q4F QCq Q2m Qjo QUn.
Import alignment.
Import Parameters.
Import QAY QagB Q6t QvA Qar QaX.
Import Qcwx Qam.
Theorem searched_recycled_write_frame {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ru:linked_row_at u r pos frontier live tag(i::rest)root).
{ apply(linked_row_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite <-(f_equal (@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(recycled_pair_segment u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal (@memory 64 F)Fr:memory u=memory s).
Qed.
End QcOd.

Module QcOe.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import QUn.
Import QcU Q6t QAY QagR QvA Qar QaX.
Import QcOd Qia Qam.
Theorem recycled_comparison_write_frame {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,table_outside_segment base bytes tab(array_keys a)nodes order cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
assert(Ru:linked_row_at pre r pos frontier live tag(i::rest)root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(overwrite_linked_row pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag) Tu Iu Vu Up))as Writes.
intros base bytes cell (HT & KS & NS & OS) Own.
rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b & len & Seg & At);unfold contained_word in At,Own;unfold segment_apart in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in *;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
assert(Ru:linked_row_at pre r pos frontier live tag(i::rest)root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as [[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros base bytes cell Apart Own;rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin).
exact(searched_recycled_write_frame pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End QcOe.

Module Q75.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import QUn.
Import QcU QAY Q6t QvA Qar QaX.
Import QcOe Qam.
Theorem public_recycled_write_frame {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite <-(f_equal (@memory 64 F)F0:memory st0=memory s).
refine(recycled_comparison_write_frame st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(linked_row_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row].
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Q75.

Module Q7H.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QKB Qg0 Qaw Qa2 Qcg.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QSs QSi QEC QUG QpD Qab1 QCq QPA.
Import QLn QbpF Qbnc Q6t.
Import Qam QbvT QbvU.
Definition routed_pool_row {F}(s:state 64 F)r pos next live tag slots root:=
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
insertion_table_layout s tab ks ns ord pos size stride cap /\node_header s tab(pool_head slots)next cap stride /\
free_node_pool s tab ns next live slots /\pool_balance pos next slots /\0<w2n next<=cap /\(forall i,live i ->0<w2n i<w2n next) /\
routed_index s tab ns ord root size pos cap live tag(fun i=>Qjo.slot_address ks i stride).
Theorem routed_pool_pair_segment {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->routed_pool_row s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct Row as(Lay & Head & Pool & Bal & Nx & Bound & Routed).
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _] Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _] _];subst;unfold ni,second_node;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(recycled_leaf_pool entry z r pos frontier i rest live value id Low Al Lay Head (pool_memory_frame s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> & G & Lz & Hz & Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(PoolPre:free_node_pool pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(pool_memory_frame z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(mapped_preserved _ entry _ _ Call M)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Ip:has_word pre(strlit "nl")i)by(apply bind_same).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Fit:w2n(after_recycled_frontier frontier rest)<=cap+1).
{ destruct rest;cbn[after_recycled_frontier];[rewrite frame_slot_offset;[lia|pose proof Lay as((_ & _ & OR) & _);change(w2n heap_limit)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(w2n ord+(cap+1)*8<=2952790016)in OR;lia]|lia]. }
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(insertion_internal_segment pre fin r (pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(recycled_leaf_segment entry z tab i frontier size (table_stride r)(array_keys a) ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End Q7H.

Module QcOf.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN Qac QNA QGG QSg QVP.
Import Qact Q4F QCq Q2m Qjo QUn.
Import alignment.
Import Parameters.
Import QAY QagB Q6t QvA Qar QaX.
Import Qcwx Qam.
Import QLn Q7H.
Lemma routed_pool_memory_frame {F}(s t:state 64 F)r pos next live tag slots root:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
routed_pool_row s r pos next live tag slots root ->routed_pool_row t r pos next live tag slots root.
Proof.
intros M D B (Layout & Head & Pool & Balance & Nx & Bound & Tree).
pose proof(pool_memory_frame s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|exact Tree]]]]]].
Qed.
Theorem routed_pool_search_frame {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=second_node frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->routed_pool_row s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab(array_keys a)ns ord cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & Index & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ru:routed_pool_row u r pos frontier live tag(i::rest)root).
{ apply(routed_pool_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite <-(f_equal (@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(routed_pool_pair_segment u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal (@memory 64 F)Fr:memory u=memory s).
Qed.
End QcOf.

Module Qddu.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import QUn.
Import QcU Q6t QAY QagR QvA Qar QaX.
Import QcOd Qia Qam.
Import Q7H QcOf Q1t Quq.
Theorem routed_pool_comparison_frame {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->routed_pool_row s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,table_outside_segment base bytes tab(array_keys a)nodes order cap(table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
assert(Ru:routed_pool_row pre r pos frontier live tag(i::rest)root)by(exact(routed_pool_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct Ru as(Lay & Head & Pool & Bal & Nx & Bound & Tree).
pose proof Lay as(Ranges & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(update_existing_footprint _ _ _ _ _ _ (header_read_at pre tab 40 nodes Tu(proj1 Ns)(proj2 Ns)) Iu Vu Up)as(Dom & Writes).
intros base bytes cell (_ & _ & NS & _) (Lo & Hi).
rewrite(f_equal (@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros Eq;apply(outside_array_excludes_node tab nodes order cap leaf cell Ranges ltac:(change(0<w2n frontier<=cap)in Nx;pose proof(Bound _ Live);lia) ltac:(unfold outside_array,segment_apart in *;lia)).
exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
assert(Ru:routed_pool_row pre r pos frontier live tag(i::rest)root)by(exact(routed_pool_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as [[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros base bytes cell Apart Own;rewrite (f_equal (@memory 64 F)Frame:memory t=memory fin).
exact(routed_pool_search_frame pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End Qddu.

Module Q8i.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Import QeQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import QUn.
Import QcU QAY Q6t QvA Qar QaX.
Import QcOe Qam.
Import Q7H QcOf Qddu.
Theorem public_routed_pool_frame {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->routed_pool_row s r pos frontier live tag(i::rest)root ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,table_outside_segment base bytes tab keys nodes order cap stride ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & Index & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite <-(f_equal (@memory 64 F)F0:memory st0=memory s).
refine(routed_pool_comparison_frame st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(routed_pool_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row].
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Q8i.

Module Quz.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Import QwG QeQ.
Import QlT QOP QNT QOE QeE QbI Qjz.
Import Q41 QJc Qam Qe9 QPo.
Import QRK Qbh QL5.
Import Q75.
Import Q8i Q7H.
Theorem reusable_set_high {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run cell High.
assert(Apart:table_outside_segment cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)).
{ apply(proj1(apart_as_segments (fun b n=>b=cell /\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w [-> ->] Seg;right;destruct Ready as(Base & Width & Wide & Contents);pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c w Seg)as(_ & _ & End);lia. }
assert(Own:contained_word cell 8 cell)by(unfold contained_word;lia).
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(public_set_high_cell s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier (Word value)key ret _ (proj1 Nx) ltac:(lia) ltac:(lia) _ Heap _ Limit M T V K Width Run cell High).
* split;[exact(conj Lay Head)|exists root,live,tag;auto].
* change(1<=array_half a)in Min;unfold cap,array_capacity;lia.
* change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+ refine(public_routed_pool_frame s t r pos frontier live tag i rest root (Word value) key ret Low An Pos _ M T V K Width Run cell 8 cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End Quz.

Module QbGZ.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Import QwG QeQ.
Import QlT QOP QNT QOE QeE QbI Qjz Qbh.
Import Q41 QJc Qam Qe9 QPo.
Theorem public_older_key_segment {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n key+size+7<=w2n tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
table_outside_segment base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r) ->
contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap (Ready & Shape) Heap Limit Older M T K V Run base bytes cell Base Len Top Apart Own.
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & Rep).
destruct slots as[|i rest].
+ destruct(linked_ready_from_row s r pos frontier live tag root Row)as(Fresh & rt & l & g & (Routed & Journal) & Bound).
destruct Row as(Lay & Head & Pool & Bal & Nx & _);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(setter_segment_frame s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier hp key value ret base bytes M Heap _ Limit _ T K V _ Base Len Top Apart Run cell Own).
* change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
* change(1<=array_half a)in Min;unfold cap,array_capacity;lia.
* right;split;[exact Width|split;[split;[exact Fresh|exists rt,l,g;auto]|lia || (repeat split;lia)]].
+ exact(public_recycled_segment s t r pos frontier live tag i rest root (Word value) key ret Low An Pos Row (or_intror Older) ltac:(pose proof(w2n_lt tab);lia) M T V K Width Run base bytes cell Apart Own).
Qed.
End QbGZ.

Module QbvV.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Import QwG QeQ.
Import QlT QOP QNT QOE QeE QbI Qjz Qbh.
Theorem public_set_older_key {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n key+size+7<=w2n tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab size (Ready & Shape) Heap Al Lim Older M T K V Run.
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ left;exact(proj2(empty_linked_set s t hp r value ret Ready Empty M T V Run)). }
set(cap:=array_capacity a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- assert(Q:resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)key size).
{ pose proof(proj1 Row)as Lay;pose proof Lay as((_ & NR & _) & KL & _).
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & End & _).
change(w2n tab+88<=w2n(array_keys a))in KL;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR.
pose proof(proj1(proj1 Lay))as Lo;change(w2n tab+88<=w2n(array_nodes a))in Lo.
change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
split;[apply query_below_header;lia|split;[lia|apply(query_before_arrays s tab(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap key Lay);[apply query_below_header;lia|lia]]]. }
exact(growing_set_row s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
assert(Fit:w2n key+size<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(public_nongrowing_set s t r pos frontier live tag slots root value key ret Base An Pos Row Room (or_intror Older)Fit M T V K Width Run)as[Old|(p & d & New)].
+ split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n heap_limit)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite frame_slot_offset;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End QbvV.

Module Qau4.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import QCq Qg7 Qeh QaX Qoa.
Import QauB Qab0 QAY QaH Qlz Qb2 QvA Qar Qjm QPA Q1B.
Theorem linked_row_frame {F}(s t:state 64 F)r pos next live tag slots root:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let stride:=table_stride r in let lanes:=table_lanes r in
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
aligned 3 ks ->table_key_width size ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,instance_segments r b len ->contained_word b len cell ->memory t cell=memory s cell) ->
linked_row_at s r pos next live tag slots root ->linked_row_at t r pos next live tag slots root.
Proof.
intros a tab size stride lanes ks ns ord cap Al Width Dom Endian Same (Layout & Head & Pool & Balance & Nx & Bound & (Idx & Parents & Entries) & Part & Prefix).
change(insertion_table_layout s tab ks ns ord pos size stride cap)in Layout;change(0<w2n next<=cap)in Nx.
assert(Step:stride=8*lanes)by reflexivity.
change(forall b n cell,table_segment tab ks ns ord cap stride b n ->contained_word b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off))).
{ intros i off Valid O;apply(Same ns ((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold contained_word;rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off)))by(intros;eapply AnyNode;auto).
assert(Routed:routed_index t tab ns ord root size pos cap live tag(fun i=>Qjo.slot_address ks i stride)).
{ pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(rollback_tree_transfer s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In) as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord ((cap+1)*8));[exact Read|right;right;right;auto|].
unfold contained_word;rewrite(order_slot_unsigned ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64) in *.
assert(Tree0:ordered_nodes s ns bits live tag) by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(transport_key_invariants s t ns ns bits live tag Tree0 (fun i=>Qjo.slot_address ks i stride)(fun i=>Qjo.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold node_word;destruct side;rewrite Node by (assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive) as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64) by(pose proof(w2n_lt ns);lia).
destruct(row_query_segment ks i size stride lanes cap Al Step Small ltac:(lia) Fit) as(_ & Cells).
assert(A:Qjo.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qjo.slot_address,byte_offset;rewrite <-(n2w_w2n i) at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le (size*8)(dimword 64) ltac:(discriminate));lia. }
unfold key_bit,loaded_byte,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks ((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
split.
- change(insertion_table_layout t tab ks ns ord pos size stride cap);pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+ intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+ split.
* destruct Pool as(H & U & All & Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(pool_links_frame s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
* split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
split;[|exact(proj2 Routed)];split;[exact(proj1 Routed)|split].
-- pose proof Idx as(_ & _ & _ & _ & _ & _ & _ & (Tree & Top & _) & _).
exact(relocated_journal_parents s (memory t)ns ns root(n2w size*n2w 8)%w live tag Parents Tree Top Node).
-- intros j J;destruct(Entries j J)as(i & E & I & Tag & Back);exists i;split.
++ change(memory t(order_slot ord j)=Word i);rewrite(Same ord((cap+1)*8));[exact E|right;right;right;auto|].
unfold contained_word;rewrite(order_slot_unsigned ord j cap OR ltac:(lia));lia.
++ split;[exact I|split;[exact Tag|change(lookup_word(memory t)ns i 16=j);unfold lookup_word;rewrite Node by (exact I||lia);exact Back]].
Qed.
End Qau4.

Module Qd4.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import QCq Qg7 Qeh QaX Qoa.
Import QauB Qab0 QAY QaH Qlz Qb2 QvA Qar Qjm QPA Q1B.
Import QaG Qau4 QuG Qia Qbh.
Lemma truncate_row_segments {F}(s t:state 64 F)hp r:
truncate_row s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,instance_segments r b len ->contained_word b len cell ->memory t cell=memory s cell) ->
truncate_row t hp r.
Proof.
intros((Base & Width & Wide & Rep) & Shape) Dom Byte Same;pose proof Rep as(Min & Al & An & Ao & End & pos & next & live & slots & Layout & _).
split.
- split;[exact Base|split;[exact Width|split;[exact Wide|exact(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _)Width eq_refl Dom Byte Same)]]].
- destruct Shape as[Empty|(p & q & vl & tag & free & root & Pos & Linked)].
+ left;unfold root_known_empty,gas_cell in *.
rewrite(Same(table_address r)88 _ (or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Layout as((Floor & NR & OR) & _);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
+ right;exists p,q,vl,tag,free,root;split;[exact Pos|exact(linked_row_frame s t r p q vl tag free root Al Width Dom Byte Same Linked)].
Qed.
Lemma truncate_row_apart {F}(s t:state 64 F)hp changed other:
truncate_row s hp other ->apart_from(instance_segments other)changed ->
memaddrs t=memaddrs s ->be t=be s ->writes_within(instance_cell changed)(memory s)(memory t) ->
truncate_row t hp other.
Proof.
intros Row Sep D B W;apply(truncate_row_segments s t hp other Row D B).
intros b len addr Seg Cell;apply W;apply(apart_cell changed b len addr);[intros c k e n [-> ->] S;exact(Sep b len e n Seg S)|exact Cell].
Qed.
End Qd4.

Module QbG0.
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
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import Qeh QKb Qoa QJX QaX.
Import alignment.
Import Qar QKF QaH Qi4 Qeh QCq QKB Qg0 Qaw Qa2.
Import QH3 QBV QC2 QiW QK8 QKO QKC Qoa QKi Qsy Qvc Qia QAY Qh9.
Import QNt QNu QvA QLn.
Import QNS Qcg Qeb.
Import QN6 QNZ Qb2 Qlz.
Import QwG QeQ.
Import QOP QNT QOE QeE QbI Qjz.
Import Q41 QJc Qam Qe9 QPo.
Import QbGZ QbvV QlT Qd4 Qbh QL5.
Lemma relocated_sibling_apart {F}(s t:state 64 F)hp stop row peer ns ord:
reusable_instance_ready s hp peer ->reusable_instance_ready t stop(relocated_row row hp ns ord) ->
apart_from(instance_segments peer)row ->apart_from(instance_segments peer)(relocated_row row hp ns ord).
Proof.
intros(Base & Width & Wide & Rep)(_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _) Old.
pose proof Layout as((H & NR & OR) & KL & KN & _).
intros b len c n Seg Target;pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Below).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply(Old b len (table_address row)88 Seg);left;auto.
- left;exact Below.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes]in KN|-*;lia.
- left;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;lia.
Qed.
Theorem older_set_with_peer {F}(s t:state 64 F)hp r peer key value ret:
truncate_row s hp r ->truncate_row s hp peer ->apart_from(instance_segments peer)r ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n key+table_bytes r+7<=w2n(table_address r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp peer /\(truncate_row t hp r \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\
truncate_row t stop(relocated_row r hp ns ord) /\apart_from(instance_segments peer)(relocated_row r hp ns ord)).
Proof.
intros Row Peer Apart Ptr Al Limit Older M T K V Run.
pose proof(public_older_key_segment s t hp r key value ret Row Ptr Limit Older M T K V Run)as W.
pose proof Peer as((Base & Width & Wide & Contents) & _).
split.
- apply(truncate_row_segments s t hp peer Peer (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(W b len c Low Len Top(proj1(apart_as_segments _ _)Apart b len Seg)Own).
- destruct(public_set_older_key s t hp r key (Word value)ret Row Ptr Al Limit Older M T K V Run)as[Same|(ns & ord & stop & Hp & Align & New)].
+ left;exact Same.
+ right;exists ns,ord,stop;exact(conj Hp(conj Align(conj New(relocated_sibling_apart s t hp stop r peer ns ord(proj1 Peer)(proj1 New)Apart)))).
Qed.
End QbG0.
