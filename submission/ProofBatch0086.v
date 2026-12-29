From Candidate Require Import ProofBatch0055 ProofBatch0056 ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0041 ProofBatch0057 ProofBatch0062 ProofBatch0058 ProofBatch0085 ProofBatch0066 ProofBatch0080 ProofBatch0026 ProofBatch0004 ProofBatch0010 ProofBatch0045 ProofBatch0005 ProofBatch0063 ProofBatch0060 ProofBatch0084 ProofBatch0077 ProofBatch0008 ProofBatch0081 ProofBatch0078 ProofBatch0067 ProofBatch0082 ProofBatch0061 ProofBatch0009 ProofBatch0073 ProofBatch0074 ProofBatch0079 ProofBatch0083 ProofBatch0076 ProofBatch0059 ProofBatch0064 ProofBatch0072 ProofBatch0070 ProofBatch0065 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0069 ProofBatch0068 ProofBatch0027 ProofBatch0075 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Stdlib Require ZArith.
From Galette.HOL.src.combin Require combin.

Module QbGL.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P QbGK QZA QbEl.
Theorem Yfee {scope:prog 64} input ctxt s0 k sys en ex ef target value addr lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
w2n fence<=w2n addr ->w2n addr+8<=w2n first ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Low End Run.
set(buf:=YE bs).
pose proof(Yn _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables&C&A&Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd96 _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:Yam mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycl;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
pose proof(Y2e mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi3 ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(Yddi input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi&Fit)|(H&_)];[left;auto|right;exact H]. }
pose proof(Yfak input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Low End Floor U P Time Tail)as Hr.
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(Hk:memory lookup addr=memory result addr)by(apply Old;lia).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YXY start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(Ymz input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:Yam lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YVb result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(Yfed lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code addr Low End)as Hf.
change(memory(Yl ef)addr=memory(Yl ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End QbGL.

Module QbGM.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P QZA Qb9L.
Theorem Yfef {scope:prog 64} input ctxt s0 k sys en ex ef target value addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap High Run.
set(buf:=YE bs).
pose proof(Yn _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables&C&A&Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd96 _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:Yam mark bs pl rows n bo arr tx log builder msg fence first)by(eapply Ycl;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
pose proof(Y2e mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi3 ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
pose proof(Yddi input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi&Fit)|(H&_)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(Yl mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(Yf61 input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Sub After)Rm Phase Mm Addr Mark Sm Cap High U P Time Tail)as Hr.
pose proof(Yd9O input ctxt s0 k _ ex result lookup addr D(Yn _ _ _ _ _ _ Sys Site)Matched High)as Hk.
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YXY start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(Ymz input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:Yam lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(YVb result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(Yddm lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code addr High)as Hf.
change(memory(Yl ef)addr=memory(Yl ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End QbGM.

Module QbGN.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P Qd8 QbM Qd4 Qap QlN Qbz Qb8 QZA QbGM QbGL.
Theorem Yfeg {scope:prog 64} input ctxt s0 k sys en ex ef target value(ev:word 64)child sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n ev<=w2n child ->YH child ->Ybg ex child msg ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ybg ef child msg.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Below(Hi&Roof&Al)Links Run.
pose proof Ix as((hp&old&fresh&warm&H&A&Lim&Bs&Tx&Fence&Msg&First&_) &_).
assert(High:forall i,i<280 ->Yaa(memory ef)child i=Yaa(memory ex)child i).
{ intros i Small;unfold Yaa;f_equal.
apply(Yfef input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite Yq by(change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Low:forall i,i+8<=176 ->Yaa(memory ef)msg i=Yaa(memory ex)msg i).
{ intros i Small;unfold Yaa;f_equal.
apply(Yfee input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run].
all:rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Ybg in*;rewrite !High,!Low by lia;exact Links.
Qed.
End QbGN.

Module QbGO.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P Qd8 QbM Qd4 Qap QlN.
Example ext_keeps_frame_pointer:keeps_key YXk Yb6B(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Import QZA QbGM.
Theorem Yfeh {scope:prog 64} input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
Ygq ex ev ->YH ev ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->(forall i,i<280 ->Yj ef ev i=Yj ex ev i) /\(Yad ex ev ->Yad ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Stack Fr Run.
destruct Stack as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&_&_&_&Below).
destruct Fr as(High&End&Al).
assert(Cells:forall i,i<280 ->Yj ef ev i=Yj ex ev i).
{ intros i Small;unfold Yj.
apply(Yfef input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite Yq by(change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Cells|apply YiL].
- assert(Code:code start=Yi)by exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
exact(Yb6C _ ex ef _(YP _ _(YP _ _(YP _ _ Code _ _ Sys)_ _ Active)_ _ Sub)ext_keeps_frame_pointer Run).
- intros i Off;apply Cells;destruct Off as[->|[->| ->]];lia.
Qed.
End QbGO.

Module QbGP.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P Qd8 QbM Qd4 Qap QlN Qaj9 Qaj6 QQ4 Qcg Qk4 QZA QbGO.
Theorem Yfei {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
Y8 ex ->Ya3 ex ev rec ->child_arena ex rec ->YH ev ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Y8 ef/\Ya3 ef ev rec/\child_arena ef rec/\(Yad ex ev ->Yad ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Arenas Stack Child Fr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Active)Sub)as Me.
destruct(Yfeh input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode(proj2(proj2(proj2 Stack)))Fr Run)as(Fields&Buffer).
destruct(Yde3 ex ef ev rec value Me Stack Child Fields Run)as(St&Ch).
split;[|exact(conj St(conj Ch Buffer))].
destruct(Yddf input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active Sub)U P Time Floor Ix Order Key Mode Run)as((next&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_).
destruct Arenas as(hp&fp&top& (Hp&Fp&Sp) & (_&_&A&B&C&_&Af&As_)).
exists next,fp,top;split.
- split;[exact H|split;[|exact(Yde1 ex ef top value Me Sp Run)]].
change(FLOOKUP(globals ef)YXk=Some(ValWord fp));rewrite(Yb6C _ ex ef _(proj1 Me)ext_keeps_frame_pointer Run);exact Fp.
- assert(Low:sourceBase<=w2n YG)by(vm_compute;discriminate).
unfold YbI;change(w2n Yz)with scratchStart in Lim;repeat split;assumption||lia.
Qed.
End QbGP.

Module QbGQ.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P Qd8 QbM Qd4 Qap QlN Qaj9 Qaj6 QQ4 Qcg Qk4 Qpa Qk3 QdH QhE QZA QbGN QbGP.
Theorem Yfej {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
YH ev ->YH root ->w2n ev<=w2n root ->
YfR ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->
(forall hp a b,YeT ex hp root a b ->exists next,YeT ef next root a b) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YfR ef ev rec root bs pl rows n bo arr tx log builder msg fence first/\(Yad ex ev ->Yad ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo(A&Ch&St&Links&a&b&G& (hp&Rows) &RL)RowsAfter Run.
destruct(Yfei input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode A St Ch Fr Run)as(Ae&Se&Ce&Buffer).
destruct(Yddf input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active Sub)U P Time Floor Ix Order Key Mode Run)as(Re&_).
destruct(proj2(proj2(proj2 St)))as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap).
pose proof(Yfeg input ctxt s0 k sys en ex ef target value ev ev sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap(N.le_refl _)Fr Links Run)as L.
pose proof(Yfeg input ctxt s0 k sys en ex ef target value ev root sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Geo Root RL Run)as Rl.
split;[|exact Buffer];split;[exact Ae|split;[exact Ce|split;[exact Se|split;[exact L|]]]].
exists a,b;exact(conj Re(conj(RowsAfter hp a b Rows)Rl)).
Qed.
End QbGQ.

Module QbGR.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P Qd8 QbM Qd4 QlN Qaj9 Qaj6 QQ4 Qcg Qk4 Qpa Qk3 QdH QhE QajD Qbz Qap.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=
w2n bs<=w2n(Yaa(memory s)msg 152) /\w2n bs<=w2n(Yaa(memory s)msg 160).
Import QZA QbGJ QbGL QbGQ.
Theorem Yfek {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys scope en ->reached scope en(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
YH ev ->YH root ->w2n ev<=w2n root ->
YfR ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles ex bs msg ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YfR ef ev rec root bs pl rows n bo arr tx log builder msg fence first/\ordered_message_handles ef bs msg/\(Yad ex ev ->Yad ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Handles Run.
pose proof Setup as(_&_&St&_&a&b&R&_&RootLinks).
pose proof(proj2(proj2(proj2 St)))as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap).
assert(Rows:forall hp a b,YeT ex hp root a b ->exists next,YeT ef next root a b).
{ intros hp ra rb Rows;pose proof Rows as(A&B&_);destruct Handles as(La&Lb);destruct RootLinks as(L&S).
apply(Yfec input ctxt s0 k sys en ex ef target value root hp ra rb sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp ltac:(lia)Root(conj L S)Rows);[rewrite A,L;exact La|rewrite B,S;exact Lb|exact Run]. }
destruct(Yfej input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Rows Run)as(SetupT&Buffer).
split;[exact SetupT|split;[|exact Buffer]].
destruct R as(h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_).
assert(Keep:forall i,i+8<=176 ->Yaa(memory ef)msg i=Yaa(memory ex)msg i).
{ intros i Small;unfold Yaa;f_equal;apply(Yfee input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Handles.
Qed.
End QbGR.

Module QbGS.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap Qbg Qado Qbf QEN Qadp QEs Qadj QVk QbM Qd8 Q9v QajE QaS.
Theorem Yfel {F}(s t:state 64 F)bs msg ret:
mapped s ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->ordered_message_handles z bs msg/\YaJ(w2n msg+176)(globals z)) ->ordered_message_handles t bs msg.
Proof.
intros M Run Code.
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGV,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao4 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto)Call)as(Bz&Hz).
apply(YdfK last t bs msg);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdGW,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(YbQ 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
apply(YdfK fin last bs msg);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YQ _ _ _ _ Validate Mm).
assert(Bg:ordered_message_handles gate bs msg)by exact(YdfK z gate bs msg Ec Bz).
assert(Hg:YaJ(w2n msg+176)(globals gate))by(destruct Hz as(h&Hp&Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq YRx YdGX,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YRx,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(YdfK gate after bs msg(Ydk _(YbQ 12)YRx(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)Bg).
- pose proof(Ydk _(YbQ 12)YRx(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
assert(Ha:YaJ(w2n msg+176)(globals after))by(destruct Hg as(h&Hp&Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(YdfL after fin(strlit "da")YdGZ YdGY bs msg ret(YQ _ _ _ _ Guard Mg)Ha(YdfK gate after bs msg Data Bg)Decision)as(u&out&Mu&Bu&Q&Eq).
apply(YdfK out fin bs msg(f_equal(@Yy _)Eq)).
exact(YdfK u out bs msg(Ydk _(YbQ 12)YdGY(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)Bu).
Qed.
End QbGS.

Module QbGT.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
YH ev ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals s ->
(forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
YwZ s(Yaa(memory s)ev 168)key ->YwZ t(Yaa(memory t)ev 168)key.
Proof.
intros Fr(_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Gl Mem(hp&Hp&Rel).
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((HL&NR&_) &_) &_).
assert(Tab:Yaa(memory s)ev 168=Yx a)by congruence.
assert(Hd:Yaa(memory t)ev 168=Yaa(memory s)ev 168).
{ unfold Yaa;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Word:forall i,i<=80 ->Yaa(memory t)(Yx a)i=Yaa(memory s)(Yx a)i).
{ intros i Small;unfold Yaa;rewrite Mem;[reflexivity|]. intros j J;apply Yp5;[exact Fr|cbn in J;intuition lia|rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yo;now rewrite Gl|]. rewrite Hd,Tab in*;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import Qaj2 QgL QajE Qbz.
Theorem Yfem {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->evaluate(delegation_charge,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Live Handles E;destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Gl:globals t=globals s)by(change(globals(Yl t)=globals s);rewrite Frame;exact(YdFh en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yl t)addr=memory s addr);rewrite Frame.
assert(Safe:YeW(Yh guestFn_charge_gas)en addr).
{ apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl Away). }
exact(YgR(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
pose proof Live as(_&_&_&_&a&b& (hp&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_).
assert(Keep:forall j,j+8<=176 ->Yaa(memory t)msg j=Yaa(memory s)msg j).
{ intros j Small;unfold Yaa;f_equal;apply Mem;intros i In Eq.
destruct Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof;apply(f_equal w2n)in Eq.
destruct In as[<-|[<-|[]]];rewrite !Yq in Eq by(pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;lia);change(w2n hp<=scratchStart)in Lim;lia. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Handles.
Qed.
End QbGT.

Module QbGU.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QYd QajH Qd8 QbM QkF QgL QG8 QajS QajU QbEx QbGT QajE Q9v.
Lemma Yfen {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YH ev ->YH root ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->
Ya s(strlit "code_address")key ->YwZ s(Yaa(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Live Handles Word Key E;destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6u s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(YdfK z t bs msg(f_equal(@Yy _)Frame)).
exact(YfbF en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(YnL s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)Handles Addr ltac:(right;right;exists key;auto)Run).
Qed.
Theorem Yfeo {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->
YdGg s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->
evaluate(YSS,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Geo Live Handles Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;exact Handles.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdGi s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
pose proof(Yfem s mid ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Live Handles C)as Keep.
assert(Wm:Ya mid(strlit "code_address")key)by(unfold Ya;now rewrite L).
exact(Yfen mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YQ _ _ _ _ C M)Fr Root Pm Keep Wm At E).
Qed.
End QbGU.

Module QbGV.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QajE QbGS QbGU Q9v QaS Qiz Qp4 QZA QbGR.
Theorem Yfep {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdW2 scope dispatch anchor origin ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->Ya s name orig ->w2n Yz<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name rest,s)=(None,t) ->
exists u last key,reached anchor origin rest u/\P u/\(Yad s ev ->Yad u ev) /\Ready u/\ordered_message_handles u bs msg/\Ya u(strlit "code_address")key/\Yd5 u bs tx key/\evaluate(rest,u)=(None,last) /\Yl t=Yl last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
- exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(YBu _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&last&Args&L&CallAt&Call&Shape&BodyAt&Body& ->).
set(en:=set_locals ls(dec_clock s))in*.
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd L)as ->.
assert(RealPrice:reached scope dispatch YiM en).
{ apply(Origins _ _(strlit "calculate_delegation_cost") [Var Local name]YiM ls rt At(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YHU _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Aen:Ya en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z/\(Yad s ev ->Yad z ev) /\ordered_message_handles z bs msg/\YaJ(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
assert(R:reached anchor origin(Yh guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(Yfek input ctxt s0 k sys dispatch(set_locals l(dec_clock en))y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(Yim s(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Root ltac:(destruct Geo as[->|G];lia) (Same s(set_locals l(dec_clock en))eq_refl Live)Handles E)as(Py&Hy&By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_&_&_&_&a&b& (h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(Yfel en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(YdGa en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Pz.
pose proof(YdGh en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed.
destruct(Ydeg input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(Yim s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz&Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[Ybof|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in*end.
destruct(evaluate(Seq YSS rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq YSS rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(YSS,g))as[[res|]u]eqn:Gate in Tail;[discriminate Tail|].
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as<-;apply YaS. }
destruct(Ydem g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (Yim z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (Ydeb z g _ _ _ Pr eq_refl eq_refl eq_refl) (YUW z g ev val eq_refl Placed)Dl Project Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
assert(Kg:Ya g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as<-;apply YaS. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(YdGk g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YUW z g ev val eq_refl Placed)Dl Project Gate).
- split.
+intros Buf;apply(YdeF g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YUW z g ev val eq_refl Placed)Dl Project Gate).
apply(YdeZ en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py&By&_);destruct(proj1 Py)as(h&fp&sp& (Hp&_) &_&Hi&_);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+split;[exact Iu|split;[|split;[unfold Ya;now rewrite Loc|exact(conj Ku(conj Tail eq_refl))]]].
exact(Yfeo g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz)Hz(YUW z g ev val eq_refl Placed)Dl Project Gate).
Qed.
End QbGV.

Module QbGW.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHR Q8D QajE Qiz Qp4 QZA QbGR QbGV.
Theorem Yfeq {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdW2 scope dispatch anchor origin ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name(Yden rest))s ->P s ->Ready s ->Ya s name orig ->w2n Yz<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name(Yden rest),s)=(None,t) ->
exists u last,reached anchor origin rest u/\P u/\(Yad s ev ->Yad u ev) /\Ready u/\ordered_message_handles u bs msg/\evaluate(rest,u)=(None,last) /\Yl t=Yl last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(Yfep input ctxt s0 k sys dispatch anchor origin s t lower name(Yden rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)
as(u&last&key&Bind&Pu&Bu&Iu&Hu&Key&Mode&Body&Exit).
unfold Yden in Bind,Body.
destruct(YBu _ _ _ _ _ _ _ _ _ Bind Body)as(vs&b&ls&rt&val&z&fin&Args&L&At&Call&Shape&RestAt&Tail&E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _(strlit "ext_code_of")[Var Local(strlit "code_address")]b ls rt Bind(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YHU _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfek input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor(Yim u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YCC u en _ _ _ Mode eq_refl eq_refl eq_refl)Fr Root ltac:(destruct Geo as[->|G];lia) (YnL u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu)Hu Call)as(Pz&Hz&Bz).
pose proof(Yddf input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active Real)U Saved Time Floor(Yim u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YCC u en _ _ _ Mode eq_refl eq_refl eq_refl)Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in*end.
exists v,fin;split;[exact RestAt|split;[exact(YnL z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(Yim z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End QbGW.

Module QbGX.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 QaF Qm2 QbK QV7 QbJ Qbp.
Definition expansion_names:=Ydr(map strlit["frame_mem_alloc";"memzero"]).
Lemma expansion_arenas {F}(s t:state 64 F)ret:mapped s ->Y8 s ->
evaluate(Yh guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->Y8 t.
Proof.
intros M A E;refine(YvZ expansion_names _(Yh guestFn_extend_memory)eq_refl s t _ M A E Logic.I).
intros f Allow vs b ls sh L x y val Mx Ax Run;change(bool_decide(strlit "frame_mem_alloc"=f)||(bool_decide(strlit "memzero"=f)||false)=true)in Allow.
repeat rewrite orb_true_iff in Allow;destruct Allow as[X|[X|X]];[apply bool_decide_spec in X|apply bool_decide_spec in X|discriminate X];subst f.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]. exact(YazG(set_locals ls x)y val(proj1 Mx)Ax Run).
- assert(Fn:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct Ax as(h&fp&sp&Ptr&Ord);exists h,fp,sp;split;[unfold YaL;rewrite(YbS0(set_locals ls x)y _(proj1 Mx)Run);exact Ptr|exact Ord].
Qed.
Definition expansion_global_keys:=map strlit["heap_ptr";"bs";"ts";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition expansion_memory {F}(s t:state 64 F)ev:=
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\
(forall a,w2n ev<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
Import Q7E QadW Qlc Qyr Qfv.
Definition Yfer {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yet s bs pl rows n bo arr tx log builder msg fence first.
Lemma Yfes {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yfer s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yfer t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E D B(P&Ix);exact(conj(YnL s t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B P)(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first Ix E D B)). Qed.
Theorem Yfet {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
Y8 t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
Yfer s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yfer t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D B Mem(Live&Ix);split;[exact(YdGx s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Arenas Keys D B Mem Live)|].
apply(YRY s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros k In;apply Keys;cbn in In|-*;tauto|exact(proj1 Mem)].
Qed.
Theorem Yfeu {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
Yfer s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yfer t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Gl D B Mem(Live&Ix);split;[exact(YdFX s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B Mem Live)|].
apply(YRY s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr H;apply Mem;intros i In;apply Yp5;try exact Fr;cbn in In;intuition lia.
Qed.
End QbGX.

Module QbGY.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Q5l Qadp QAh QXn QLf Q8j QHR QaK QaG QbU Qa6 QaF Qd8 QbM QajH.
Definition buffer_setup_leaf(p:prog 64):=(match p with panLang.Store a e=>Yvn[64;72;184]a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p||match p with
|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YdGm(YgJ op))
|DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(YgJ op)(YdGo op))
|_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=YdGm(YgJ op) \/p=price_and_warm(YgJ op)(YdGo op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)YdGP(Yob op)=true/\
keeps_operand_on_descent(YgJ op)(buffer_warm_leaf op)(Yob op)=true/\
fallthrough_check buffer_setup_leaf YdGP(YdGo op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Import QajW QbGX Qlc Qyr Qfv.
Lemma Yfev {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->
YdFU(Yob op)s(fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad u ev)q.
Proof.
intros M Fr Root Order Q x y R((P&Ix) &Buf)Run.
destruct(Ydeq op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order Q x y R(conj P Buf)Run)as(Py&By).
split;[split;[exact Py|]|exact By].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Ex:YF x ev)by exact(proj1(proj1(proj2(proj2 P)))).
apply orb_true_iff in Q as[Store|Read].
- destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) =_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAb _ _ _ x ev dst v Store Ex A V)as(i&scalar&J& -> & ->).
apply(YRY x y bs pl rows n bo arr tx log builder msg fence first Ix);try assumption.
+intros;now rewrite(proj2(Ybj _ _ _ _ Run)).
+intros addr Small;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));apply Yp5;try exact Fr;cbn in J;intuition lia.
- apply(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first Ix);[exact(Ydk _(YbQ 5)q Read x y None(YP _ _(proj1 M)_ _ R)Run)|exact Dom|exact Byte].
Qed.
End QbGY.

Module QbGZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q7E Qm2 Qpa QQ QaK QadW QaG Qak Qap Qav Qat Qag QG Qbw QaB QbU QEa.
Import string.
Import mlstring.
Open Scope N_scope.

Import QU Qadr QbGX.
Lemma Yfew {F}(s t:state 64 F)dst len base size
ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->
evaluate(YFg dst len,s)=(None,t) ->
let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->locals t=locals s/\ P t.
Proof.
intros M Fr Root Order D N Low High Run P Live.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YPd s t dst len base size(proj1 M)D N
ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Run)as(L&G&W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
split;[exact L|]. apply(Yfet s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order);try assumption.
- destruct(proj1(proj1 Live))as(h&fp&top&Ptr&Ord);exists h,fp,top;split;[unfold YaL in*;now rewrite G|exact Ord].
- intros k _;now rewrite G.
- split;[intros a A;apply W;left;lia|intros a A _ _;apply W;right;lia].
Qed.

Lemma Yfex {F}(s t:state 64 F)e w
ev rec root bs pl rows n bo arr tx log builder msg fence first:
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s e=Some(ValWord w) ->evaluate(panLang.Store(Yfn(strlit "ev")32)e,s)=(None,t) ->
let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros Fr Root Order V Run P Live.
pose proof(Ydx s _ ev 32(proj1(proj1(proj2(proj2(proj1 Live))))))as Addr.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(Yfeu s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order(proj2(Ybj _ _ _ _ Run))Dom End);[|exact Live].
intros a H;apply(proj2(proj2(YbH _ _ _ _ _ _ Addr V Run)));apply H;cbn;auto.
Qed.

Lemma Yfey {F}(s t:state 64 F)dst len base size newlen rv
ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->Ya s(strlit "nlen")newlen ->
evaluate(YdH0 dst len,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order D N Low High New Run P Live.
destruct(YaD(YFg dst len)_ _ _ _ eq_refl Run)as(u&Clear&Rest).
destruct(YaD(panLang.Store(Yfn(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
destruct(Yfew s u dst len base size ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order D N Low High Clear Live)as(Loc&Pu).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in*;now rewrite Loc).
pose proof(Yfex u v _ newlen ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order V Store Pu)as Pv.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;first[exact Pv|exact(Yfes v(empty_locals v)ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Pv)].
Qed.
End QbGZ.

Module QbGa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q7E Qm2 Qpa QQ QaK QadW QaG Qak Qap Qav Qat Qag QG Qbw QaB QbU QEa.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add[Ygk 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match Yc9 with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq(If expansion_cond growth_arm panLang.Skip)(YdH0 clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(Ygk 32)(Dec(strlit "cap")One(Ygk 40)
(Dec(strlit "nlen")One(Op Add[Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:Yc9=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.

Import Q39 QbGX QbGZ.
Theorem Yfez {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N)rv:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYk in Run by(rewrite YUB by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 _ Ev(Ycf s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Ygk 40)=Some v2)in R2.
rewrite(YeI s ev 40 _ Ev(Ycf s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y4t "len" "expand_by")=Some v3)in R3.
rewrite(Y2h _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbYk in B3 by(rewrite YUB by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeI entry ev 24 _ Ev(Ycf s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Ygk 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Pe:P entry)by exact(Yfes s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(Yfey entry u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order A Sz
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New B3 Pe)as Pu.
unfold P;apply(Yfes u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End QbGa.

Module QbGb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q7E Qm2 Qpa QQ QaK QadW QaG Qak Qap Qav Qat Qag QG Qbw QaB QbU QEa.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN.
Local Opaque evaluate.
Import Qajd Q39 Qa0 Qm2 Qhz QZ Qacn QM7.
Definition capacity_delta:=Op Sub[Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add[Ygk 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(Yfn(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(Ydf1 capacity_delta)(Seq(YFg slack_start capacity_delta)install_capacity).


Lemma eval_capacity_delta {F}(s:state 64 F)cap nc:Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.

Import Qajf QbGX.
Lemma Yff0 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap nc:word 64):
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t/\locals t=locals s/\Yj t ev 24=Word base/\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(Ya4 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya4 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Ydf2 s u _ fp sp(nc-cap)%w(proj1 M)(proj1(proj1 Live))Fp Sp Ord
(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2(proj1 Live)))))).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YQ _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Ygk 24)=Some(ValWord base)).
{ apply(YeI u ev);[exact Ev|apply(Ycf u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Ygk 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YPd u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybj _ _ _ _ Store))as Lt;pose proof(proj2(Ybj _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfn(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply Ydx;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbH _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:Y8 t).
{ destruct Au as(h&f&top&Ptr&Good);exists h,f,top;split;[unfold YaL;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[|split;[congruence|split;[|lia]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(Yfet s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+intros k I;rewrite Gt,Gv;apply Keys;exact I.
+split;[intros a H;rewrite Wt by(apply Yp5;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold Yj;rewrite High;[exact Base|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa6.Ydn ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End QbGb.

Module QbGc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q7E Qm2 Qpa QQ QaK QadW QaG Qak Qap Qav Qat Qag QG Qbw QaB QbU QEa.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN.
Local Opaque evaluate.
Import Qajd Q39 Qa0 Qm2 Qhz QZ Qacn QM7 Qajf QaD.
Definition cap_name:=strlit "ncap".
Definition growth_choice:=match growth_arm with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition initial_capacity:=match growth_arm with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition proposed_capacity(c len:word 64):=if w2n c<? w2n len then(len+n2w 1024)%w else c.
Definition choice_state {F}(s:state 64 F)(c len:word 64):=
if w2n c<? w2n len then set_var cap_name(ValWord(len+n2w 1024)%w)s else s.
Lemma doubled_capacity {F}(s:state 64 F)cap:Ya s(strlit "cap")cap ->
eval s initial_capacity=Some(ValWord(cap*n2w 2)%w).
Proof. intro C;cbn[initial_capacity growth_arm Yc9 Yh guestFn_extend_memory body eval extra.OPT_MMAP];rewrite C;reflexivity. Qed.
Lemma capacity_choice_run {F}(s t:state 64 F)c len:
Ya s cap_name c ->Ya s(strlit "nlen")len ->evaluate(growth_choice,s)=(None,t) ->
t=choice_state s c len.
Proof.
intros C L E.
change(evaluate(If(Cmp Lower(Var Local cap_name)(Var Local(strlit "nlen")))
(Assign Local cap_name(Op Add[Var Local(strlit "nlen");panLang.Const(n2w 1024)]))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,L in E.
cbn[ValWord]in E;change(word_cmp Lower c len)with(c<+len)%w in E;rewrite word_lo_w2n in E;unfold choice_state.
destruct(w2n c<? w2n len);cbn[ValWord]in E.
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in E;cbn iota in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite L in E;cbn in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(n2w 1024+n2w 0:word 64)%w with(n2w 1024:word 64)in E;injection E as<-;reflexivity.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity.
Qed.
Lemma proposed_room c len:w2n len+1024<dimword 64 ->w2n len<=w2n(proposed_capacity c len).
Proof.
intros Fit;unfold proposed_capacity;destruct(w2n c<? w2n len)eqn:Small;[|apply N.ltb_ge in Small;exact Small].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1024:word 64))with 1024;rewrite N.mod_small by lia;lia.
Qed.

Import Qaji QbGX QbGb.
Theorem Yff1 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap newlen:word 64):
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t/\Yj t ev 24=Word base/\w2n base+w2n newlen<=w2n ev/\
(forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdU _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya4 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yy after=Yy s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
pose proof(Yfes s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Yff0 after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest Pa)as(Pu&Lu&Bu&Room).
split;[unfold P;apply(Yfes u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply YcJ;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
End QbGc.

Module QbGd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q7E Qm2 Qpa QQ QaK QadW QaG Qak Qap Qav Qat Qag QG Qbw QaB QbU QEa.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN.
Local Opaque evaluate.
Import Q39 Qaji QaF QbGX QbGZ QbGc.
Theorem Yff2 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N)(fp sp:word 64)rv:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYk in Run by(rewrite YUB by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 _ Ev(Ycf s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Ygk 40)=Some v2)in R2.
rewrite(YeI s ev 40 _ Ev(Ycf s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y4t "len" "expand_by")=Some v3)in R3.
rewrite(Y2h _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaD(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
assert(Pe:P entry)by exact(Yfes s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(Yff1 entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch Pe)as(Pm&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeI mid ev 24 _(proj1(proj1(proj2(proj2(proj1 Pm))))) (Ycf mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Ygk 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Yfey mid u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev rec root bs pl rows n bo arr tx log builder msg fence first Mm Fr Root Order A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Tail Pm)as Pu.
unfold P;apply(Yfes u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End QbGd.

Module QbGe.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QbM QbGX QbGa QbGd.
Lemma Yff3 {F} op(u v out:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first val:
(op=244 \/op=250) ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
reached(Yob op)u Yc9 v ->Yfer v ev rec root bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(Yc9,v)=(Some(panSem.Return val),out) ->
Yad v ev ->Yfer out ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand(fp&Fp&Floor&Len&Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(YdHO op u v Op(proj1 Mu)R)as(amount&Sz&Bound).
destruct(proj1(proj2(proj1 Pv)))as(f&sp&Fp' &Sp&Ord&Below);rewrite Fp in Fp';injection Fp' as<-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Yaa(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Yaa(memory v)ev 24)in*;set(len:=Yaa(memory v)ev 32)in*;set(cap:=Yaa(memory v)ev 40)in*.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybp).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybp).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybp).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite<-E;exact Sz').
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(Yfez v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia)Expand Pv).
- exact(Yff2 v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Pv).
Qed.
End QbGe.

Module QbGf.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import Qbx QjD Qax Qmd Qbl Qtb Qadt QXn QOU Qbg QaF QQ QaMh Qd8 QbM QkF Qa6 QaK QaG Qce Qadq QEs QajN QajH Q9G QVk QajY Qajb QadY Qajm Qadl Q8D QajW.
Definition remaining_setup_call f:=YdGP f&&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)remaining_setup_call(Yob op)=true/\
fallthrough_check buffer_setup_leaf remaining_setup_call(Ydeo op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
Import Qajn QbGX QbGe QAX.
Theorem Yff4 {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun v=>Yfer v ev rec root bs pl rows n bo arr tx log builder msg fence first in
forall q f args,remaining_setup_call f=true ->YN q f args ->YdFV(Yob op)s(fun v=>P v/\Yad v ev)q f args.
Proof.
intros Op M Fr Gap Root Order P q f args Allow Here x p ls rt rv z R(Px&B)Entry Run.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->P x ->P y).
{ intros u v E;exact(Yfes u v ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude];pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(YdGl _ _ _ _ _ _ _ _ _ R Here Entry)as Site.
set(en:=set_locals ls(dec_clock x))in*;assert(Pen:P en)by exact(Same x en eq_refl Px).
assert(Be:Yad en ev)by exact(Yen x en ev eq_refl B).
pose proof Entry as(vs&_&L&_);assert(Ev:YF x ev)by exact(proj1(proj1(proj2(proj2(proj1 Px))))).
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 Mx)in L;pose proof(YbQ 12 f Read vs p ls rt L en z _(proj1 Mx)Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_);split;[exact(Yfes en z ev rec root bs pl rows n bo arr tx log builder msg fence first Data D Byte Pen)|exact(Yen en z ev Data Be)]. }
unfold YdFZ in Named;apply Ymc in Named;destruct Named as[<-|[<-|Names]].
+split;[exact(YdfD x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order(or_introl eq_refl)Px Entry Run)|exact(Yddj x z(strlit "charge_gas")args p ls rt ev _ eq_refl Mx Ev Entry Run B)].
+split;[exact(YdfD x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order(or_intror eq_refl)Px Entry Run)|].
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Y65,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
exact(Yen x z ev(Ydey en z ev rv Mx Fr Ev Run)B).
+destruct Names as[<-|[<-|[<-|[<-|[]]]]];try discriminate Exclude.
*discriminate NotExt.
*assert(Fe:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fe L)as ->.
destruct(classical_dec(FLOOKUP(locals en)(strlit "expand_by")=Some(ValWord(n2w 0:word 64))))as[Zero|NZ].
-- pose proof(YdGL en z rv Zero Run)as Eq;split;[exact(Same en z Eq Pen)|exact(Yen en z ev(f_equal(@Yy _)Eq)Be)].
-- split;[exact(Yff3 op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site Pen NZ Run Be)|exact(YdfC op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site(proj1 Pen)NZ Run Be)].
Qed.
End QbGf.

Module QbGg.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QAh QXn QLf Q8j QHR QajX QajV Qd8 QbM Qiz Qajn QajW QZA QbGW QbGY QbGf QbGX QbEy.
Theorem Yff5 {scope:prog 64} input ctxt s0 k sys dispatch op s t lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(Yot op)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
(op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=YgJ op in let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yad s ev ->Ya s name(ev+n2w 240)%w ->evaluate(Yob op,s)=(None,t) ->
P t/\Yad t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YdW2 scope dispatch(Yob op)s).
{ intros q x f args b ls rt At Here Enter;eapply Yn;[exact Parent|exact(Y6E Yg6(Yot op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u/\Yad u ev).
assert(Same:forall x y:state 64 _,Yl y=Yl x ->J x ->J y).
{ intros x y E(Px&B);split;[apply(Yfes x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yen x y ev(f_equal(@Yy _)E)B)]. }
pose proof(Yfev op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(Yff4 op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_&Keeps&_);destruct(remaining_setup_checks op Op)as(Checked&Tail).
refine(YdGO(Yob op)s J(YgJ op)(ev+n2w 240)%w Same(buffer_warm_leaf op)remaining_setup_call _ _ _ Checked Keeps s t(reached_root _ _) (conj Ps Buf)Key Run).
- intros q Allow x y R(Px&B)Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+exact(Leaf q M Fr Root Geo L x y R(conj Px B)E).
+subst q;split;[exact(YfbG x y(YgJ op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root Px Word E)|exact(Yder x y(YgJ op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root(proj1 Px)Word E B)].
+subst q;destruct(proj2 Px)as(Ix&Handles).
pose proof(Ydep op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yq;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(Yfeq input ctxt s0 k sys dispatch(Yob op)s x y lower(YgJ op)(Ydeo op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yz)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as(u&last&At&Pu&Bu&Iu&Hu&Rest&Eq).
apply(Same last y Eq);exact(YdFW(Yob op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call _ Tail u last At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
Qed.
End QbGg.

Module QbGh.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QAh Qpa QbM Qfv QbF6 Qyr QDW QbDJ Qn5 QbGI QO5 QbGg Qai Qan Qa8 QCD Qcg.
Theorem Yff6 {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(Yh(Yaz op))s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
(op=244 \/op=250) ->Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
Yet s bs pl rows n bo arr tx log builder msg fence first ->
P s ->Yad s ev ->evaluate(Yh(Yaz op),s)=(Some(panSem.Return ret),t) ->
Ydga t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars&Ar&Stack&Links&a&b&G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YfbR op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto)Ms Ars Ar Geo Fr SeparatedRanges Stack(conj Buf Entries)Links G Run)
as(u&last&Suffix&Body&End&Key&Bu&ArsU&ArU&StU&LinkU&GU).
assert(Cut:prefix_target Yg6[] (Yot op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yot op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(YfSl op _ u last ret Op eq_refl Cut(path_mapped _ _ _ _ Ms Suffix)Body)as(pre&en&mid&flag&Prefix&Data&Inner&Call&Args&Exit&SuffixTransfer).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu&Iu).
destruct(Yff5 input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Handler Suffix)U Saved Time Floor Order Op(proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges(conj AtU Iu)Bu Key Prefix)as((Pre&Ipre) &Bpre).
assert(En:ready en).
{ apply(YnL pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(YbD _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:Yet en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(YbD _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE&ArE&StE&LinkE&ac&sk&GE).
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2: { assert(Rejected:Yed t ev rec bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(YfSf en mid ev rec flag bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ien)Call Zero)as(_&Im).
exact(YjU last t ev rec bs pl rows n bo arr tx log builder msg fence first End(SuffixTransfer ev rec bs pl rows n bo arr tx log builder msg fence first(proj1 Geo)Im)). }
destruct Rejected as(S&It);split;[exact It|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo))S)]]].
destruct Live as((hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&_) & (f&top&Fp' &Sp' &Inside) &_).
rewrite Sp in Sp';injection Sp' as<-;lia.
}
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yfeb input ctxt s0 k _ s en mid ev rec tail bs pl rows n bo arr tx log builder msg fence first ac sk
D Site Kind(Yn _ _ _ _ _ _ Suffix Inner) (proj1 StE)ArsE ArE Geo Ien
(YdEl en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE(proj1 Geo)LinkE)
Call Args Floor)as(Im&child&cr&Fc&Low&Gap&St).
split;[exact(YKG mid t bs pl rows n bo arr tx log builder msg fence first Eq Im)|].
exists child,cr;split;[exact Fc|split;[exact Low|split;[exact Gap|]]].
exact(YhZ mid t child cr(f_equal(@Yy _)Eq)St).
Qed.
End QbGh.

Module QbGi.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QAh QXn QLf Q8j QHR QajX QajV QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qk3.

Import QbGh.
Theorem Yff7 input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys driver head ->reached driver head YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
(op=244 \/op=250) ->Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s Yaq=Some(ValWord(n2w op)) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad s ev ->evaluate(YA,s)=(None,t) ->
Ydga t bs pl rows n bo arr tx log builder msg fence first \/
(exists exn z,evaluate(dispatcher,Ya0 s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YP _ _ Cs _ _(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Drive Site)))).
pose proof(YiO driver head s t(n2w op)C Site Fetch Call)as Ds.
destruct(YaN YI YA s)as(j&W).
destruct(Yhj s t(n2w op)j C Fetch Call W)as(z&cost&Price& [(rv&Run& -> &_)|(exn&h&Fail&_)]).
2:{ right;exists exn,z;exact Fail. }
destruct(Yet8 driver head(Ya0 s(n2w op))z op rv Op C eq_refl Ds Run)as(en&last&ret&Hen&Entry&Body&End).
pose proof(f_equal(@Yy _)Entry:Yy en=Yy s)as Data.
pose proof(Yff6 input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo(YKG s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (YnL s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Live)(Yen s en ev Data Buf)Body)as Good.
assert(Same:Yl(set_locals(locals s)z)=Yl last)by exact End.
assert(Transfer:Ydga last bs pl rows n bo arr tx log builder msg fence first ->Ydga(set_locals(locals s)z)bs pl rows n bo arr tx log builder msg fence first).
{ intros(I&active&ptr&F&Low&Gap&St);split;[exact(YKG last _ bs pl rows n bo arr tx log builder msg fence first Same I)|exists active,ptr;split;[exact F|split;[exact Low|split;[exact Gap|change(Ya3(Yl(set_locals(locals s)z))active ptr);now rewrite Same]]]]. }
left;exact(Transfer Good).
Qed.
End QbGi.

Module QbGj.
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
Open Scope N_scope.
Import Parameters.
Import Qam QU QJ QT QN QaD QQ Qac QDS QXd Qyl Qdt Qbm QaJ QaX Qf5 QAM Qaa QdQ Qb4.
Local Opaque evaluate Yi.
Import QO5 Qn5 Q9Z QBo QeZ Qcg.

 
Lemma Yff8 {F}(s z t:state 64 F)exn bs pl rows n bo arr tx log builder msg fence first:
mapped z ->Ydga z bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YvR,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
Ydga t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Ix&ev&rec&Fr&Low&Gap&Stack)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
destruct(Yhs caught t exn(proj1 M)eq_refl Catch)
as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YjU z entry ev rec bs pl rows n bo arr tx log builder msg fence first
eq_refl(conj Stack Ix))as((Ev&Cur&Empty&Placed) &G).
pose proof(YVY entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(YdgR entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first
M G Empty Ev Fr Cur Low Gap Arg Body)as Iu.
destruct(YjU u t ev rec bs pl rows n bo arr tx log builder msg fence first
End(conj St Iu))as(S&I).
split;[exact I|exists ev,rec;auto].
Qed.
End QbGj.

Module QbGk.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QAh QXn QLf Q8j QHR QajX QajV QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qrb Qa4 Qbe QbF2 QbB Qqj QoR Qk3 QbGi QbEP QbGj Qn5 Qaf Qaa QbT.
Theorem Yff9 input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->Yaj bs tx ->
let L:=fun st=>Ydga st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->lower<=clock b ->~YdED a ->L a ->Yet b bs pl rows n bo arr tx log builder msg fence first/\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->~YdgW a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244/\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,Yjf ev rec tail/\YH root/\(root=ev \/w2n ev+280<=w2n root) /\YfR a ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yh(Yaz(w2n op)))en ->
YfR en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yad en ev ->Yet en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh(Yaz(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last ->L last)) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head Yca x/\Yet x bs pl rows n bo arr tx log builder msg fence first/\(Yao Yar x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
apply(YfbM head ended rv lower bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Hd))Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary&Layout&Exit).
destruct(classic(w2n op=244 \/w2n op=250))as[Call|Different];[|apply Ordinary;tauto].
destruct(Layout Call)as(ev&rec&tail&root&Sep&Fr&Geo&Ready&Buf).
destruct(Yff7 input ctxt s0 k sys head(w2n op)a b lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr Geo Fetch(proj1 La)Ready Buf Step)as[Done|[exn[z Fail]]];[exact Done|].
assert(Ma:mapped a)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd At)))).
pose proof(YiO YA a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YfZ9 YA a(Ya0 a(n2w(w2n op)))z(w2n op)exn Call
(proj1 Ma)eq_refl Ds Fail)as(en&last&Hen&Entry&Body&End).
pose proof(f_equal(@Yy _)Entry:Yy en=Yy a)as Data.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hen Step Body)as TimeLast.
pose proof(Exit Call ev rec tail root en last exn Sep Fr Geo(Yn _ _ _ _ _ _ At Hen)
(YnL a en ev rec root bs pl rows n bo arr tx log builder msg fence first Data
(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready)
(Yen a en ev Data Buf)
(YKG a en bs pl rows n bo arr tx log builder msg fence first Entry(proj1 La))
Body(N.le_trans _ _ _ Bound TimeLast))as(I&child&ptr&F&Low&Gap&Stack).
destruct(YaN YI YA a)as(j&W).
destruct(Yhj a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)
as(z' &cost&Price& [(val&Run' &_)|(err&h&Run' &Catch&_)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as<- <-.
refine(Yff8 a z b exn bs pl rows n bo arr tx log builder msg fence first
(YQ _(Ya0 a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
destruct(YjU last z child ptr bs pl rows n bo arr tx log builder msg fence first
End(conj Stack I))as(Sz&Iz).
split;[exact Iz|exists child,ptr;auto].
Qed.
End QbGk.

Module QbGl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QSo Qcg Qmw QdX Qf5 QjE Qch Qbr QaN QjP QhY QnE QeV QQC QQ QQZ QQH Qqn Qak QaG QSW Qaw QeJ QbZ QWE Qbf QAh QbF3 QbM Qfv QjR Qe8 QaD.
Import extra.

Local Example masked_quiet:YeH(strlit "to_address_masked")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YffA {F} key sh f args q root(start s t:state 64 F)err price:
YrE f=Some price ->code s=Yi ->
reached root start(DecCall key sh f args q)s ->
evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
Yy t=Yy s \/
exists mid last,YxA s mid key f args/\reached root start q mid/\
evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),last) /\Yl t=Yl last.
Proof.
intros Price C Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
- destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
right;exists(set_var key v(set_locals(locals s)z)),last;split.
+exists vs,b,ls,rt,v,z;exact(conj A(conj L(conj Call eq_refl))).
+split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
- injection E as -> -> <-.
unfold YrE in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
+apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as Eq;subst b.
left;exact(YOG(set_locals ls(dec_clock s))z _ _ C Call).
+destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate Price].
exfalso;exact(Yjw(b,set_locals ls(dec_clock s))C
(YrU _ _ _ _ _ _ C Entry masked_quiet)_ _ Call err eq_refl).
Qed.
End QbGl.

Module QbGm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QSo Qcg Qmw QdX Qf5 QjE Qch Qbr QaN QjP QhY QnE QeV QQC QQ QQZ QQH Qqn Qak QaG QSW Qaw QeJ QbZ QWE Qbf QAh QbF3 QbM Qfv QbGl Qn5 Qyr.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YffB {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->
(Yad s ev/\Yet s bs pl rows count bo arr tx log builder msg fence first) ->YgT s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
Yed t ev rec bs pl rows count bo arr tx log builder msg fence first \/
exists u last,reached root start tail u/\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last/\
(Yad u ev/\Yet u bs pl rows count bo arr tx log builder msg fence first) /\YgT u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Ypg s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YWD Scan s t:=right;injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YWD Scan s t.
- destruct p;try solve[YWD Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(YrE f)as[cost|]eqn:Price;[|YWD Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(YffA _ _ _ _ _ _ _ _ _ _ _ Price(proj1 M)Site Run)
as[Same|(mid&last&Bind&At&Body&End)].
{ left;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split.
- exact(YhZ s t ev rec Same(proj1 Live)).
- exact(lookup_handles_data s t _ _ _ _ _ _ _ _ _ _ _ _(proj2 Buf)Same D B). }
destruct(YXy s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs&body&ls&rt&val&z&_&_&Call& ->);exact(YQ _ _ _ _ Call M)).
pose proof(YdFe operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfbN s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(YZz s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as[Early|(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To)].
{ left;exact(YjU last t ev rec _ _ _ _ _ _ _ _ _ _ _ _ End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem YffC {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YH ev ->(Yad s ev/\Yet s bs pl rows n bo arr tx log builder msg fence first) ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh(Yaz op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
Yed t ev rec bs pl rows n bo arr tx log builder msg fence first \/
exists u last,reached(Yh(Yaz op))s(Yot op)u/\
evaluate(Yot op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last/\
(Yad u ev/\Yet u bs pl rows n bo arr tx log builder msg fence first) /\YgT u ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Ypg s u ev/\globals u=globals s/\Ya u(YgJ op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold Yot,YcML.
destruct(scan_message_operands 8(Yh(Yaz op)))as[q price]eqn:Cut;cbn.
destruct(YffB(YgJ op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as[Early|(u&last&R&E&Frame&Bu&G&Hi&Gl&Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QbGm.

Module QbGn.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QkG QGT QjE Qf5 QAh QbF4 QbM Qfv QbF5 QbGm Qn5.
Theorem YffD {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->Y8 s ->child_arena s rec ->Yjf ev rec tail ->YH root ->
(root=ev \/w2n ev+280<=w2n root) ->Ya3 s ev rec ->(Yad s ev/\Yet s bs pl rows n bo arr tx log builder msg fence first) ->Ybg s ev msg ->
Ydb s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(Yh(Yaz op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
Yed t ev rec bs pl rows n bo arr tx log builder msg fence first \/
exists u last,reached(Yh(Yaz op))s(Yot op)u/\
evaluate(Yot op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last/\
Ya u(YgJ op)(ev+n2w 240)%w/\(Yad u ev/\Yet u bs pl rows n bo arr tx log builder msg fence first) /\Y8 u/\child_arena u rec/\Ya3 u ev rec/\Ybg u ev msg/\
Ydb u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(YdEl s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(YffC op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)
as[Done|(u&last&R&Body&Eq&Bu& (St&New) &High&Gl&Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h&f&top&Ptr&Ord);exists h,f,top;split;[unfold YaL in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdFB s u ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybg u root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybg;split;congruence. }
exact(YdEl u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QbGn.

Module QbGo.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE QBp QoU QaN QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QXn QLf Q8j QHR QajX QajV QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qrb Qa4 Qbe QbF2 QbB Qqj QoR Qk3 QbGi QbEP QbGj Qn5 Qaf Qaa QbT QbGk QbGn QQH QAh Qf5 Qbr.
Theorem YffE input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->Yaj bs tx ->
let L:=fun st=>Ydga st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->lower<=clock b ->~YdED a ->L a ->Yet b bs pl rows n bo arr tx log builder msg fence first/\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->~YdgW a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244/\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,Yjf ev rec tail/\YH root/\(root=ev \/w2n ev+280<=w2n root) /\YfR a ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yot(w2n op))en ->
Ya en(YgJ(w2n op))(ev+n2w 240)%w ->
YfR en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yad en ev ->Yet en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yot(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last ->L last)) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head Yca x/\Yet x bs pl rows n bo arr tx log builder msg fence first/\(Yao Yar x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
apply(Yff9 input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary&Layout&Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars&Ar&Stack&Links&ac&sk&G).
destruct(YffD(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)
as[(S&I)|(u&z&Reach&Eval&End&Key& (Bu&Iu) &Au&Cu&Su&Lu&Gu)].
- split;[exact I|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo))S)]]].
destruct Ready as((hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&_) & (f&top&Fp' &Sp' &Inside) &_).
rewrite Sp in Sp';injection Sp' as<-;lia.
- pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Body Eval)as Tz.
destruct(Exit Call ev rec tail root u z exn Geo Fr Place
(Yn _ _ _ _ _ _ Site Reach)Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval(N.le_trans _ _ _ TimeLast Tz))
as(I&child&ptr&F&Low&Gap&St).
destruct(YjU z last child ptr bs pl rows n bo arr tx log builder msg fence first
End(conj St I))as(S&J).
split;[exact J|exists child,ptr;auto].
Qed.
End QbGo.

Module QbGp.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi.
Open Scope N_scope.
Import finite_map.
Import QN Qk5 QJ Qa7 Qbi.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QC2 QjP Qaw Qac QcI QU QOr QeY Qacf QGw QoU Qch QjE Qag Qab Qap Qn5 QeF Qe2 Qeo Qbq Qaa Qe8 QDW QRT.
Local Example Ybuy:evm_free YeH after_started=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YffF {F} op(s t:state 64 F)err:
(op=244 \/op=250) ->mapped s ->
evaluate(Yot op,s)=(Some(Exception(strlit "EvmErr")err),t) ->
evaluate(Yob op,s)=(Some(Exception(strlit "EvmErr")err),t) \/
exists pre en mid,evaluate(Yob op,s)=(None,pre) /\Yy pre=Yy en/\
reached(Yot op)s(Yh guestFn_generic_call)en/\
Yl7 en/\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\
Yl t=Yl mid.
Proof.
intros Kind M Run.
assert(Cut:prefix_target Yg6[] (Yot op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yot op)))after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YDo _ _ _ Cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(site&last&Path&Site&Bind)];[left;exact Early|right].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:Yl7(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(Yll _ _ _ _ Site)).
pose proof(YdFS op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(Yll _ _ _ _ Site),(proj1 M)in Fn;apply Yaod in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Ykw(Yot op)))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_&&_)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as ->_.
exfalso;refine(Yjw(after_started,_)_ Ybuy _ _ Tail err eq_refl).
exact(proj1(YQ _ _ _ _ Body(path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End QbGp.

Module QbGq.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE QBp QaN QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QXn QLf Q8j QHR QajX QajV QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qrb Qa4 Qbe QbF2 QbB Qqj QoR Qk3 QbGi QbEP QbGj Qn5 Qaf Qaa QbT QbGk QbGn QQH QAh Qf5 Qbr QbGo QbGp QbGg QoU Qyr.
Theorem YffG input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->Yaj bs tx ->
let L:=fun st=>Ydga st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->lower<=clock b ->~YdED a ->L a ->Yet b bs pl rows n bo arr tx log builder msg fence first/\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->~YdgW a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244/\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,Yjf ev rec tail/\YH root/\(root=ev \/w2n ev+280<=w2n root) /\YfR a ev rec root bs pl rows n bo arr tx log builder msg fence first/\Yad a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yot(w2n op))en ->
Ya en(YgJ(w2n op))(ev+n2w 240)%w ->
YfR en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yad en ev ->Yet en bs pl rows n bo arr tx log builder msg fence first ->
(evaluate(Yob(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last ->L last) /\
(forall g,reached(Yot(w2n op))en Ybn g ->
YfR g ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yad g ev ->Yet g bs pl rows n bo arr tx log builder msg fence first ->
Yl7 g ->evaluate(Ybn,g)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last ->L last))) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head Yca x/\Yet x bs pl rows n bo arr tx log builder msg fence first/\(Yao Yar x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
apply(YffE input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary&Layout&Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
destruct(YffF(w2n op)en last exn Call Me Body)
as[Early|(pre&g&mid&Prefix&Data&Reach&Quiet&Throw&End)].
- exact(proj1(Exit Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix)Early TimeLast).
- destruct(Yff5 input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)
as((Pre&Ipre) &Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(YbD _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Body Throw)as Tmid.
destruct(proj2(Exit Call ev rec tail root en mid exn Geo Fr Place Site Key Ready Buf Ix)
g Reach(YnL pre g ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data)Dom Byte Pre)
(Yen pre g ev(eq_sym Data)Bpre)
(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data)Dom Byte)
Quiet Throw(N.le_trans _ _ _ TimeLast Tmid))as(I&child&ptr&F&Low&Gap&St).
destruct(YjU mid last child ptr bs pl rows n bo arr tx log builder msg fence first
End(conj St I))as(S&J).
split;[exact J|exists child,ptr;auto].
Qed.
End QbGq.

Module QbGr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qlc Q0y QbDG QbDH QqM Qx7 Qrj QaB Qn5 QbDI QbDM Qe8.
Local Example refund_quiet:evm_free YeH Ypu=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YffH {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YPE,s)=(Some(Exception evm_tag rv),t) ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YFx(Yux 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx(Yux 72 "reservoir")_ u t rv(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFx Ypu _ v t rv(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))refund_quiet End)as(w&Cond&Push).
pose proof(YfSc s u ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(YfSc u v ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(YfSd v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(YqG YIG w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect(YQ _ _ _ _ Cond Mv)Fr Iw Push eq_refl).
Qed.
End QbGr.

Module QbGs.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Local Opaque evaluate Yi.
Lemma YffI {F}(s t:state 64 F)ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first:
code s=Yi ->YH ev ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yaoo s gas bank ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return val),t) ->
(exists m,val=ValWord m) /\ Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fr((Ev&Cur& (empty&Empty) &Stack) &Ix)Args Run.
pose proof Stack as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Floor&Ord&Top).
destruct(YP7 s t fp sp val C Sp Fp Ord Run)as(m&V&Low&High&Globals).
destruct(YVK s t fp sp gas bank val C Sp Fp Ord Args Run)
as(region&Above&End&Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with|-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold Ya3,YF;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+exists empty;rewrite Key by discriminate;exact Empty.
+apply(YfBL s t ev Stack).
*intros a(i&In& ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YRY s t bs pl rows n bo arr tx log builder msg fence first Ix _ D B _).
+intros k In;apply Key;destruct In as[<-|[<-|[<-|[]]]];discriminate.
+intros a H;apply Keep;left;lia.
Qed.
End QbGs.

Module QbGt.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Local Opaque evaluate Yi.
Import QbGs QRT Qjs Qwe Qe8 QbDO QjP Qbh.
Lemma YffJ {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(snd YxF,s)=(Some(Exception evm_tag err),t) ->
Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run.
destruct(YDo _ _ _ QCg.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v&last&Path&Here&Bind)].
{ destruct(evaluate_invariants _ _ _ _ Early)as(D&_&B&_).
exact(YdgB s t ev rec bs pl rows n bo arr tx log builder msg fence first
(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s t _(proj1 M)Early)D B I). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep.
pose proof(YdgB s v ev rec bs pl rows n bo arr tx log builder msg fence first
(eq_trans(eq_sym Data)Keep)(YbD _ _ _ _ Here)(Qbh.reached_byte_order _ _ _ _ Here)I)as Iv.
assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybn in Bind,Here;rewrite Yaox in Bind,Here.
assert(Avoid:@Y83 F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YJa x vs p ls rt Look)as(-> &_).
exact(Yjw(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd7w true _ _ _ _(strlit "cm")One(strlit "child_message")Yaow launch_tail err Cv Avoid Here Bind)
as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YJa(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct(YffI(set_locals ls(dec_clock v))mid ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first Cv Fr
(YjU v(set_locals ls(dec_clock v))ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Iv)Typed Body)as([m ->] &Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(Yll _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfSr site fin m err Cs Cm Tail)as Same.
apply(YjU fin t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans Exit End)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
exact(YdgB site fin ev rec bs pl rows n bo arr tx log builder msg fence first Same D B
(YjU mid site ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im)).
Qed.
End QbGt.

Module QbGu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qlc Q0y QbDG QbDH Qx7 Qrj QaB Qn5 QbDF QbDI Qbh Qkl QbDM QbGr QbGt Qe8 QqM.
Theorem YffK {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->
Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfSo s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yed u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YfSb s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbh.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto. }
apply(YjU last t ev rec bs pl rows n bo arr tx log builder msg fence first End).
destruct Cases as[->| ->].
- exact(YffH u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
- exact(YffJ u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
Qed.
End QbGu.

Module QbGv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaU Qbq QDT.
Open Scope N_scope.
Local Opaque evaluate.
Import Qac Qao Qaw QU QEN QaP Qbf QXn Qe8.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop)(key:mlstring)(w:word 64).
Variable transfer:forall x y,Yl y=Yl x ->P x ->P y.
Variable exit_frame:forall x y,Yl y=Yl x ->Q x ->Q y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->
forall x t,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdGN root start P key w site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->Ya x key w ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->YN site f args ->
forall x b ls rt err t,reached root start site x ->P x ->Ya x key w ->
QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem YffL p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->
forall x t err,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn[fallthrough_check keeps_operand_on_descent];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t err R Px Key E;exact(leaves q H x t err R Px Key E)|]end;try discriminate.
- intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply Yat;[apply YdGM;exact No|exact Key]|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;
apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
{ injection E as -> <-;exact(IHp1 A KA x z err(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Px Key L). }
apply(IHp2 B KB z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold Ya;rewrite(Ybk key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check(conj eq_refl eq_refl)x b ls rt err z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow(conj eq_refl eq_refl)x b ls rt err z R Px Key)end;[exists vs;auto|exact B]. }
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u err At);[apply(transfer z en eq_refl)|apply Yat;[apply YdGM;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End QbGv.

Module QbGw.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import Qbx QjD Qax Qmd Qbl Qtb Qadt QXn QOU Qbg QaF QQ QaMh Qd8 QbM QkF Qa6 QaK QaG Qce Qadq QEs QajN QajH Q9G QVk QajY Qajb QadY Qajm Qadl Q8D QajW QbGf Qe8 QVz.
Lemma YffM {F}(x t:state 64 F)f args b ls rt err:
mapped x ->remaining_setup_call f=true ->QJ.entry_call x f args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->
Yy t=Yy x.
Proof.
intros M Allow Entry Run.
pose proof Entry as(vs&_&L&_).
set(en:=set_locals ls(dec_clock x))in*.
assert(Quiet:YeH f=true ->False).
{ intro Q;exact(Yjw(b,en) (proj1 M) (YrU x f args b ls rt(proj1 M)Entry Q)_ _ Run err eq_refl). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude].
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 M)in L;exact(YbQ 12 f Read vs b ls rt L en t _(proj1 M)Run). }
unfold YdFZ in Named;apply Ymc in Named;destruct Named as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
try discriminate Exclude;try discriminate NotExt;try solve[exfalso;apply Quiet;vm_compute;reflexivity].
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
exact(YbNC en t _ err(proj1 M)Run).
Qed.
Lemma YffN {F}(x t:state 64 F)q err:
mapped x ->buffer_setup_leaf q=true ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Yy t=Yy x.
Proof.
intros M Allow Run;apply orb_true_iff in Allow as[Store|Read].
- destruct q;try discriminate Store;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?v with _=>_ end]=>destruct v;try discriminate Run end.
- exact(Ydk _(YbQ 5)q Read x t _(proj1 M)Run).
Qed.
End QbGw.

Module QbGx.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QAh QXn QLf Q8j QHR QajX QajV Qd8 QbM Qiz Qajn QajW QZA QbGW QbGY QbGf QbGX QbEy QbGv QbGw Qe8.
Theorem YffO {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(Yot op)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
(op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=YgJ op in let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yad s ev ->Ya s name(ev+n2w 240)%w ->
(forall x y ex,reached(Yob op)s(price_and_warm name(YdGo op))x ->
P x/\Yad x ev ->Ya x name(ev+n2w 240)%w ->
evaluate(price_and_warm name(YdGo op),x)=(Some(Exception evm_tag ex),y) ->
P y/\Yad y ev) ->
evaluate(Yob op,s)=(Some(Exception evm_tag err),t) ->
P t/\Yad t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Price Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YdW2 scope dispatch(Yob op)s).
{ intros q x f args b ls rt At Here Enter;eapply Yn;[exact Parent|exact(Y6E Yg6(Yot op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u/\Yad u ev).
assert(Same:forall x y:state 64 _,Yl y=Yl x ->J x ->J y).
{ intros x y E(Px&B);split;[apply(Yfes x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yen x y ev(f_equal(@Yy _)E)B)]. }
pose proof(Yfev op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(Yff4 op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_&Keeps&_);destruct(remaining_setup_checks op Op)as(Checked&Tail).
assert(Data:forall(x y:state 64 _)p r,J x ->evaluate(p,x)=(r,y) ->Yy y=Yy x ->J y).
{ intros a b p r(Pa&Ba)E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
split;[exact(Yfes a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(Yen a b ev Eq Ba)]. }
refine(YffL(Yob op)s J J(YgJ op)(ev+n2w 240)%w Same Same
(buffer_warm_leaf op)remaining_setup_call _ _ _ _ _ Checked Keeps s t err(reached_root _ _) (conj Ps Buf)Key Run).
- apply(YdGO(Yob op)s J(YgJ op)(ev+n2w 240)%w Same(buffer_warm_leaf op)remaining_setup_call).
+intros q Allow x y R(Px&B)Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
*exact(Leaf q M Fr Root Geo L x y R(conj Px B)E).
*subst q;split;[exact(YfbG x y(YgJ op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root Px Word E)|exact(Yder x y(YgJ op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R)Fr Root(proj1 Px)Word E B)].
*subst q;destruct(proj2 Px)as(Ix&Handles).
pose proof(Ydep op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yq;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(Yfeq input ctxt s0 k sys dispatch(Yob op)s x y lower(YgJ op)(Ydeo op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yz)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as(u&last&At&Pu&Bu&Iu&Hu&Rest&Eq).
apply(Same last y Eq);exact(YdFW(Yob op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call _ Tail u last At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
+intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros q Allow x y ex R Jx Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+exact(Data x y _ _ Jx E(YffN x y q ex(path_mapped _ _ _ _ M R)L E)).
+subst q;exfalso;exact(Yjw(YdGm(YgJ op),x) (YP _ _(proj1 M)_ _ R)
ltac:(vm_compute;reflexivity)_ _ E ex eq_refl).
+subst q;exact(Price x y ex R Jx Word E).
- intros site f args Allow Here x b ls rt ex y R Jx Word Enter E.
exact(Data(set_locals ls(dec_clock x))y _ _(Same x(set_locals ls(dec_clock x))eq_refl Jx)E
(YffM x y f args b ls rt ex(path_mapped _ _ _ _ M R)Allow Enter E)).
Qed.
End QbGx.

Module QbGy.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QajE QbGS QbGU Q9v QaS Qiz Qp4 QZA QbGR Qabr QqE Qwe Qe8 QaMc QYd QbGw QbGf.
Lemma YffP {F} k sh fn args p(s t:state 64 F)err:
evaluate(DecCall k sh fn args p,s)=(Some(Exception evm_tag err),t) ->clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
Lemma YffQ {F} f:f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" ->@Y83 F f.
Proof.
intros H vs p ls rt Look x y ex Code Bad.
assert(Quiet:evm_free YeH p=true).
{ destruct H as[->| ->].
- assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fd in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look];vm_compute;reflexivity.
- assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fc in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look];vm_compute;reflexivity. }
exact(Yjw(p,x)Code Quiet _ _ Bad ex eq_refl).
Qed.
Lemma YffR {F}(s t:state 64 F)err:
mapped s ->evaluate(YSS,s)=(Some(Exception evm_tag err),t) ->Yy t=Yy s.
Proof.
intros M Run;unfold YSS in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;discriminate Run].
assert(Avoid:@YDu F QYd.delegated_warm).
{ intros a b ex Code E;exact(Yjw(QYd.delegated_warm,a)Code eq_refl _ _ E ex eq_refl). }
pose proof(YcMr _ _ s t err(proj1 M)Avoid Run)as E.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))],s)=(Some(Exception evm_tag err),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate E.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
exact(YffM s z(strlit "charge_gas") [RField 2(Var Local(strlit "dl"))]b ls rt err M eq_refl
(ex_intro _ vs(conj A(conj L Tick)))B).
Qed.
End QbGy.

Module QbGz.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QajE QbGS QbGU Q9v QaS Qiz Qp4 QZA QbGR Qabr QbGy QbGX Qe8.
Theorem YffS {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdW2 scope dispatch anchor origin ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->Ya s name orig ->w2n Yz<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name rest,s)=(Some(Exception evm_tag err),t) ->
(Yfer t ev rec root bs pl rows n bo arr tx log builder msg fence first/\
(Yad s ev ->Yad t ev)) \/
exists u last key,reached anchor origin rest u/\P u/\(Yad s ev ->Yad u ev) /\Ready u/\ordered_message_handles u bs msg/\Ya u(strlit "code_address")key/\Yd5 u bs tx key/\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D).
- exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(Yd7v _ _ _ _ _ _ _ _ _ _(proj1 Ms) (YffQ _(or_introl eq_refl))At Run)as(vs&b&ls&rt&val&z&last&Args&L&CallAt&Call&BodyAt&Body&Exit).
set(en:=set_locals ls(dec_clock s))in*.
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd L)as ->.
assert(RealPrice:reached scope dispatch YiM en).
{ apply(Origins _ _(strlit "calculate_delegation_cost") [Var Local name]YiM ls rt At(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YffP _ _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,Yl y=Yl x ->P x ->P y).
{ intros x y E;apply(YnL x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Aen:Ya en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z/\(Yad s ev ->Yad z ev) /\ordered_message_handles z bs msg/\YaJ(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yi)Fc Look)as ->.
assert(R:reached anchor origin(Yh guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(Yfek input ctxt s0 k sys dispatch(set_locals l(dec_clock en))y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(Yim s(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Root ltac:(destruct Geo as[->|G];lia) (Same s(set_locals l(dec_clock en))eq_refl Live)Handles E)as(Py&Hy&By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_&_&_&_&a&b& (h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(Yfel en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(YdGa en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Pz.
pose proof(YdGh en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed.
destruct(Ydeg input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(Yim s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz&Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[Ybof|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in*end.
destruct(evaluate(Seq YSS rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq YSS rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(YSS,g))as[[res|]u]eqn:Gate in Tail.
{ injection Tail as -> <-;left.
pose proof(YffR g u err(path_mapped _ _ _ _ M G)Gate)as Mg.
destruct(evaluate_invariants _ _ _ _ Gate)as(Dg&_&Bg&_).
assert(Eout:Yl t=Yl u)by exact Exit.
assert(Data:Yy t=Yy z)by(exact(eq_trans(f_equal(@Yy _)Eout)Mg)).
split.
- exact(Yfes z t ev rec root bs pl rows n bo arr tx log builder msg fence first
Data(eq_trans(f_equal(@memaddrs _ _)Eout)Dg) (eq_trans(f_equal(@be _ _)Eout)Bg)
(conj Pz(conj Iz Hz))).
- intros Buf;apply(Yen z t ev Data).
apply(YdeZ en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py&By&_);destruct(proj1 Py)as(h&fp&sp& (Hp&_) &_&Hi&_);split;[exact(By Buf)|exists h;exact(conj Hp Hi)]. }
right.
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as<-;apply YaS. }
destruct(Ydem g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (Yim z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (Ydeb z g _ _ _ Pr eq_refl eq_refl eq_refl) (YUW z g ev val eq_refl Placed)Dl Project Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
assert(Kg:Ya g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as<-;apply YaS. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(YdGk g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YUW z g ev val eq_refl Placed)Dl Project Gate).
- split.
+intros Buf;apply(YdeF g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz) (YUW z g ev val eq_refl Placed)Dl Project Gate).
apply(YdeZ en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py&By&_);destruct(proj1 Py)as(h&fp&sp& (Hp&_) &_&Hi&_);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+split;[exact Iu|split;[|split;[unfold Ya;now rewrite Loc|exact(conj Ku(conj Tail Exit))]]].
exact(Yfeo g u ev rec root bs pl rows n bo arr tx log builder msg fence first val(path_mapped _ _ _ _ M G)Fr Root Geo(Same z g eq_refl Pz)Hz(YUW z g ev val eq_refl Placed)Dl Project Gate).
Qed.
End QbGz.

Module QbH0.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHR Q8D QajE Qiz Qp4 QZA QbGR QbGV Qabr QbGy QbGX Qe8 QbGz.
Theorem YffT {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->YdW2 scope dispatch anchor origin ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name(Yden rest))s ->P s ->Ready s ->Ya s name orig ->w2n Yz<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name(Yden rest),s)=(Some(Exception evm_tag err),t) ->
(Yfer t ev rec root bs pl rows n bo arr tx log builder msg fence first/\
(Yad s ev ->Yad t ev)) \/
exists u last,reached anchor origin rest u/\P u/\(Yad s ev ->Yad u ev) /\Ready u/\ordered_message_handles u bs msg/\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(YffS input ctxt s0 k sys dispatch anchor origin s t err lower name(Yden rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)
as[Early|(u&last&key&Bind&Pu&Bu&Iu&Hu&Key&Mode&Body&Exit)];[left;exact Early|right].
unfold Yden in Bind,Body.
destruct(Yd7v _ _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Bind)) (YffQ _(or_intror eq_refl))Bind Body)as(vs&b&ls&rt&val&z&fin&Args&L&At&Call&RestAt&Tail&E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _(strlit "ext_code_of")[Var Local(strlit "code_address")]b ls rt Bind(conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(YffP _ _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfek input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor(Yim u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YCC u en _ _ _ Mode eq_refl eq_refl eq_refl)Fr Root ltac:(destruct Geo as[->|G];lia) (YnL u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu)Hu Call)as(Pz&Hz&Bz).
pose proof(Yddf input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active Real)U Saved Time Floor(Yim u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)Order eq_refl(YCC u en _ _ _ Mode eq_refl eq_refl eq_refl)Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in*end.
exists v,fin;split;[exact RestAt|split;[exact(YnL z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(Yim z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End QbH0.

Module QbH1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaU Qbq QDT.
Open Scope N_scope.
Local Opaque evaluate.
Import Qac Qao Qaw QU QEN QaP Qbf QXn Qe8.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop).
Variable transfer:forall x y,Yl y=Yl x ->P x ->P y.
Variable exit_frame:forall x y,Yl y=Yl x ->Q x ->Q y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->
forall x t,reached root start p x ->P x ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YdFV root start P site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->YN site f args ->
forall x b ls rt err t,reached root start site x ->P x ->
QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem YffU p:fallthrough_check leaf allow p=true ->
forall x t err,reached root start p x ->P x ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn[fallthrough_check];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ x t err R Px E;exact(leaves q H x t err R Px E)|]end;try discriminate.
- intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];eapply(IHp Check en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E.
{ injection E as -> <-;exact(IHp1 A x z err(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Px L). }
apply(IHp2 B z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A x z);[eapply reached_child;[exact R|constructor]|exact Px|exact L]|exact E].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A x t err(reached_child _ _ _ _ _ _ R Path)Px E)|exact(IHp2 B x t err(reached_child _ _ _ _ _ _ R Path)Px E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check(conj eq_refl eq_refl)x b ls rt err z R Px)end;[exists vs;auto|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow(conj eq_refl eq_refl)x b ls rt err z R Px)end;[exists vs;auto|exact B]. }
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply(IHp Check en u err At);[apply(transfer z en eq_refl)|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End QbH1.

Module QbH2.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QAh QXn QLf Q8j QHR QajX QajV Qd8 QbM Qiz Qajn QajW QZA QbGW QbGY QbGf QbGX QbEy QbGv QbGw Qe8 QbGx QbH0 QbH1.
Theorem YffV {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(Yot op)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
(op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=YgJ op in let P:=fun u=>Yfer u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Yad s ev ->Ya s name(ev+n2w 240)%w ->
evaluate(Yob op,s)=(Some(Exception evm_tag err),t) ->
P t/\Yad t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:YdW2 scope dispatch(Yob op)s).
{ intros q x f args b ls rt At Here Enter;eapply Yn;[exact Parent|exact(Y6E Yg6(Yot op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u/\Yad u ev).
assert(Same:forall x y:state 64 _,Yl y=Yl x ->J x ->J y).
{ intros x y E(Px&B);split;[apply(Yfes x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact Px]|exact(Yen x y ev(f_equal(@Yy _)E)B)]. }
pose proof(Yfev op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(Yff4 op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_&Keeps&_);destruct(remaining_setup_checks op Op)as(Checked&Tail).
assert(Data:forall(x y:state 64 _)p r,J x ->evaluate(p,x)=(r,y) ->Yy y=Yy x ->J y).
{ intros a b p r(Pa&Ba)E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
split;[exact(Yfes a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(Yen a b ev Eq Ba)]. }
refine(YffO input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo Ps Buf Key _ Run).
intros x y ex R(Px&B)Word E;destruct(proj2 Px)as(Ix&Handles).
pose proof(Ydep op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite Yq;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(YffT input ctxt s0 k sys dispatch(Yob op)s x y ex lower(YgJ op)(Ydeo op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R(proj1 Px)Ix Word ltac:(change(w2n Yz)with scratchStart;pose proof(proj1 Fr);lia)ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia)E)as[(Done&Frame)|(u&last&At&Pu&Bu&Iu&Hu&Rest&Eq)];[exact(conj Done(Frame B))|].
apply(Same last y Eq).
refine(YffU(Yob op)s J J Same Same buffer_setup_leaf remaining_setup_call
(YdFW(Yob op)s J Same buffer_setup_leaf remaining_setup_call(fun q C=>Leaf q M Fr Root Geo C)Call)
Call _ _ _ Tail u last ex At(conj(conj Pu(conj Iu Hu))(Bu B))Rest).
- intros q Allow a b rv Reach Ja Eval.
exact(Data a b _ _ Ja Eval(YffN a b q rv(path_mapped _ _ _ _ M Reach)Allow Eval)).
- intros site f args Allow Here a body ls rt rv b Reach Ja Enter Eval.
exact(Data(set_locals ls(dec_clock a))b _ _(Same a(set_locals ls(dec_clock a))eq_refl Ja)Eval
(YffM a b f args body ls rt rv(path_mapped _ _ _ _ M Reach)Allow Enter Eval)).
Qed.
End QbH2.

Module Qus.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QN QQ QJ QaJ Qde Qcn Qcz Qav Qax Qiq QfM QbJ Qbl QT.
Open Scope N_scope.
Import Qai QbDl.
Theorem YyG {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->lower<=clock s ->Y8 s.
Proof.
intros M B U Pairs Site Bound.
refine(YkR YfVI start s YA lower dispatch_external dispatch_after_init eq_refl eq_refl _ _ _ M B U Pairs eq_refl Site Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qus.

Module QbH3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qac QaX QaJ Qbe Qa4 QaL QbB Qcm QpG QaY Qdn QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaqa QaM QkN Qai Qde Qcg Qb3 Qqm.
Lemma YffW {F}(start s:state 64 F)lower ev rec:
code start=Yi ->YL6 start ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->lower<=clock s ->Ya3 s ev rec ->
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec.
Proof.
intros C Banks U P At Cut(_&Cur&_).
destruct(YeF _ _ _ _ start s dispatch_iteration_route C At)as(iter&I&R).
destruct(YAQ start iter C I)as(head&pre&H&Path&On&Iter);subst iter.
assert(Route:forall ds p(x:state 64 F)q y,follows_route ds p x q y ->clock y<=clock x).
{ induction ds as[|d rest IH];intros p x q y Run;[destruct Run as[_ ->];lia|].
destruct Run as(b&u&_&Edge&Tail);pose proof(YAD _ _ _ _ Edge);pose proof(IH _ _ _ _ Tail);lia. }
assert(Tick:lower+1<=clock pre).
{ pose proof(Route _ _ _ _ _ R)as Time;change(clock s<=clock pre-1)in Time.
destruct(YeQ pre On)as(w&_&_&Nz);lia. }
destruct(YcCp QG.entry_call start lower(lower+1)ltac:(lia)U P)as(U1&P1).
destruct(Banks lower U1 P1 head pre H Path On Tick)
as(child&ptr&tail&root&stack& ((_&Prev&_) & (base&cap&top&_&_&Top&Bound&_) &_) &_).
pose proof(f_equal(@globals 64 F) (dispatch_route_frame _ _ R):globals s=globals pre)as G.
rewrite G,Prev in Cur;injection Cur as<-.
exists top;rewrite G;exact(conj Top Bound).
Qed.
End QbH3.

Module QbH4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qac QaX QaJ Qbe Qa4 QaL QbB Qcm QpG QaY Qdn QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaa Qaf QT Qaqa Qr7 QahE Q0f Qam Qck QcP.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YffX {F}(start sys x:state 64 F):
code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Yca x ->
exists head,reached system_body sys driver head/\driver_prefix head x.
Proof.
intros C Base At;assert(All:forall p s,reached system_body sys p s ->
(p=driver_sequence ->exists head,reached system_body sys driver head/\s=Yc4 head) /\
(p=Yca ->exists head,reached system_body sys driver head/\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(YdEF YdEH start s t p driver_sequence(proj2 internal_driver_sites)C(Yn _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 1))=Some v)in H;injection H as<-;reflexivity end.
- pose proof(YdEF YdEG start s t p Yca(proj1 internal_driver_sites)C(Yn _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+destruct(seq_child_cases _ _ _ _ _ Edge)as[(_& ->)|(Bad&_)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head&H& ->);exists head;split;[exact H|constructor].
+destruct(proj2 IH eq_refl)as(head&H&Seen);exists head;split;[exact H|exact(YdEI head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.

Theorem YffY {F}(start sys x:state 64 F):
code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys YV x ->
exists head pre,reached system_body sys driver head/\driver_prefix head pre/\Yao Yar pre=true/\x=dec_clock pre.
Proof.
intros C Base At;inversion At as[|p s q u Here Edge];subst.
pose proof(YdEF YdEO start s x p YV(proj2 iteration_parent)C(Yn _ _ _ _ _ _ Base Here)Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(YffX start sys s C Base Here)as(head&Begin&Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold Yao;match goal with G:eval s Yar=Some(ValWord ?w),NZ:?w<>_,Cl:clock s<>_|- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.

Theorem YffZ {F}(start sys head a:state 64 F):
code start=Yi ->reached QG.entry_call start system_body sys ->
reached system_body sys driver head ->reached driver head YA a ->
exists pre,driver_prefix head pre/\Yao Yar pre=true/\Yl a=Yl(dec_clock pre).
Proof.
intros C Base Hd At.
destruct(YdZP _ _ _ _ system_body start sys a dispatch_iteration_route
ltac:(vm_compute;reflexivity)C Base(Yn _ _ _ _ _ _ Hd At))as(iter&I&R).
destruct(YffY start sys iter C Base I)as(h&pre&Visit&Past&On&Eq).
assert(h=head)by(exact(YWM sys h head(YP _ _ C _ _ Base)Visit Hd)).
subst h iter;exists pre;exact(conj Past(conj On(dispatch_route_frame _ _ R))).
Qed.
End QbH4.

Module QbH5.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE QBp QaN QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QXn QLf Q8j QajX QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qrb Qa4 Qbe QbF2 QbB Qqj QoR Qk3 QbGi QbEP QbGj Qn5 Qaf Qaa QbT QbGk QbGn QQH QAh Qf5 Qbr QbGo QbGp QbGg QoU Qyr QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qb8 Qav Qjv QkN QbH3.
Lemma Yffa input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->Yaj bs tx ->
(w2n op=244 \/w2n op=250) ->
Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yot(w2n op))en ->
Ya en(YgJ(w2n op))(ev+n2w 240)%w ->
YfR en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yad en ev ->Yet en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yot(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
Yed last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
destruct(YffF(w2n op)en last exn Call Me Body)
as[Early|(pre&g&mid&Prefix&Data&Reach&Quiet&Throw&End)].
- destruct(YffV input ctxt s0 k sys head(w2n op)en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Early)
as(((_&_&S&_) &I) &_);exact(conj S I).
- destruct(Yff5 input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)
as((Pre&Ipre) &Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(YbD _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(YnL pre g ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data)Dom Byte Pre)as(_&_&Stack&_).
pose proof(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data)Dom Byte)as Ig.
exact(YjU mid last ev rec bs pl rows n bo arr tx log builder msg fence first End
(YffK g mid ev rec exn bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Me Reach) (proj1 Geo)(conj Stack Ig)Throw)).
Qed.
Theorem Yffb input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->Yaj bs tx ->
(w2n op=244 \/w2n op=250) ->
Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yh(Yaz(w2n op)))en ->
YfR en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yad en ev ->Yet en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh(Yaz(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
Yed last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars&Ar&Stack&Links&ac&sk&G).
destruct(YffD(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)
as[(S&I)|(u&z&Reach&Eval&End&Key& (Bu&Iu) &Au&Cu&Su&Lu&Gu)].
- exact(conj S I).
- apply(YjU z last ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(Yffa input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Geo Fr Place(Yn _ _ _ _ _ _ Site Reach)Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval).
Qed.
End QbH5.

Module QbH6.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE QBp QaN QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QXn QLf Q8j QajX QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qrb Qa4 Qbe QbF2 QbB Qqj QoR Qk3 QbGi QbEP QbGj Qn5 Qaf Qaa QbT QbGk QbGn QQH QAh Qf5 Qbr QbGo QbGp QbGg QoU Qyr QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qb8 Qav Qjv QkN QbH3 QbH4 Qid QGt Qb9a QbH5 QaF.
Theorem Yffc input ctxt s0 k sys head a b(op:word 8)lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YL6 start ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->Yaj bs tx ->
reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->
Yet a bs pl rows n bo arr tx log builder msg fence first ->
Yf86 bs pl rows n bo arr tx log builder msg fence first a ->
Ydga b bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix
((ev&rec&acc&store&Fr&Lo&Gap&Stack&Memory) &v&r&_&_& (V&_) &Buf).
pose proof(proj1 Stack)as Ev;unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound(evaluate_clock _ _ _ _ Step))as Time.
pose proof(YyG start a lower M(Qau.Yae _ _ _ D)U P Site Time)as Arena.
destruct(YffW start a lower ev rec(proj1 M)Banks U P Site Time Stack)as(top&Top&Below).
assert(Ready:YfR a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
rewrite Sp in Top;injection Top as<-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:Yjf ev rec[])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(Yff7 input ctxt s0 k sys head(w2n op)a b lower ev rec[]ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr(or_introl eq_refl)Fetch Ix Ready Buf Step)as[Done|[exn[z Fail]]];[exact Done|].
pose proof(YiO YA a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YfZ9 YA a(Ya0 a(n2w(w2n op)))z(w2n op)exn Call
(proj1 Ma)eq_refl Ds Fail)as(en&last&Hen&Entry&Body&End).
pose proof(f_equal(@Yy _)Entry:Yy en=Yy a)as Data.
pose proof(Yffb input ctxt s0 k sys head op lower ev rec[]ev en last exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Sep Fr(or_introl eq_refl) (Yn _ _ _ _ _ _ At Hen)
(YnL a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data
(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready)
(Yen a en ev Data Buf)
(YKG a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)
Body)as Thrown.
destruct(YaN YI YA a)as(j&W).
destruct(Yhj a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)
as(z' &cost&Price& [(val&Run' &_)|(err&h&Run' &Catch&_)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as<- <-.
refine(Yff8 a z b exn bs pl rows n bo arr tx log builder msg fence first
(YQ _(Ya0 a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
destruct(YjU last z ev rec bs pl rows n bo arr tx log builder msg fence first
End Thrown)as(Sz&Iz).
split;[exact Iz|exists ev,rec;auto].
Qed.
End QbH6.

Module QbH7.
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
Open Scope N_scope.
Import Parameters.
Import Qam QU QJ QT QN QaD QQ Qac QDS QXd Qyl Qdt Qbm QaJ QaX Qf5 QAM Qaa QdQ Qb4.
Local Opaque evaluate Yi.
Import QO5 Qn5 Q9Z QBo QeZ Qcg.

 
Import Qid QdX Qad5.
Lemma Yffd {F}(s z t:state 64 F)exn bs pl rows n bo arr tx log builder msg fence first:
mapped z ->YlU bs pl rows n bo arr tx log builder msg fence first z ->
evaluate(YvR,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
YlU bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros M(ev&rec&a&b&Fr&Low&Gap&L)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
destruct(Yhs caught t exn(proj1 M)eq_refl Catch)
as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yil z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)as((Ev&Cur&Empty&Placed) &G).
pose proof(YVY entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(YdDE entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b M G Empty Ev Fr Cur Low Gap Arg Body)as Mem.
apply(YpS bs pl rows n bo arr tx log builder msg fence first u t End).
exists ev,rec,a,b;exact(conj Fr(conj Low(conj Gap(conj St Mem)))).
Qed.
End QbH7.

Module QbH8.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi.
Open Scope N_scope.
Import finite_map.
Import QN Qk5 QJ Qa7 Qbi.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QC2 QjP Qaw Qac QcI QU QDW QOr QeY Qacf QGw QoU Qch QjE Qag Qab Qap Qn5 QeF Qe2 Qeo Qbq Qaa.

Import QdX Qpm QDx Qd8.
Theorem Yffe {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(Ykw p)=fst(Ykw(Yot op)) ->
prefix_target Yg6[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag,evaluate(YdK p,s)=(None,pre) /\Yy pre=Yy en/\
reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
Yl7 en/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(forall ev rec,YH ev ->YiG mid ev rec ->YiG t ev rec).
Proof.
intros Kind Actual Cut M Run.
destruct(YgF _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Yl7(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(Yll _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdFS op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(Yll _ _ _ _ Site),(proj1 M)in Fn;apply Yaod in Fn;subst b.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
exists pre,(set_locals ls(dec_clock site)),mid,flag;split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|]]]]].
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
split.
2:{ intros ev rec Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(YM9 fin t ev rec End).
exact(Ysl after_started post fin ev rec 1 _ started_tail_checked Mp Fr(YM9 mid post ev rec eq_refl Im)Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End QbH8.

Module QbH9.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QAh Qpa QbM Qfv QbF6 Qyr QDW QbDJ Qn5 QbGI QO5 QbGg Qai Qan Qa8 QCD Qcg QdX Qid QbH8 QbDL QDx Qpm QGt Qd8.
Definition Yfff {F}(start:state 64 F)bs pl rows n bo arr tx log builder rootmsg fence first:=
forall f caller s t ev rec tail a b,reached QG.entry_call start(Yh f)caller ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
reached(Yh f)caller Ybn s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjf ev rec tail ->
Yet s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydb s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yl7 s ->
w2n YG<=w2n bs ->
Yad s ev ->YFN t.
Theorem Yffg {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch(Yh(Yaz op))s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
(op=244 \/op=250) ->Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
Yet s bs pl rows n bo arr tx log builder msg fence first ->
P s ->Yad s ev ->evaluate(Yh(Yaz op),s)=(Some(panSem.Return ret),t) ->
Yfff start bs pl rows n bo arr tx log builder msg fence first ->YFN t.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run Launch.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars&Ar&Stack&Links&a&b&G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YfbR op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto)Ms Ars Ar Geo Fr SeparatedRanges Stack(conj Buf Entries)Links G Run)
as(u&last&Suffix&Body&End&Key&Bu&ArsU&ArU&StU&LinkU&GU).
assert(Cut:prefix_target Yg6[] (Yot op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yot op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(Yffe op _ u last ret Op eq_refl Cut(path_mapped _ _ _ _ Ms Suffix)Body)as(pre&en&mid&flag&Prefix&Data&Inner&Call&Args&Exit&SuffixTransfer).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu&Iu).
destruct(Yff5 input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active(Yn _ _ _ _ _ _ Handler Suffix)U Saved Time Floor Order Op(proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges(conj AtU Iu)Bu Key Prefix)as((Pre&Ipre) &Bpre).
assert(En:ready en).
{ apply(YnL pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(YbD _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:Yet en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(YbD _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE&ArE&StE&LinkE&ac&sk&GE).
pose proof(Yen pre en ev(eq_sym Data)Bpre)as Ben.
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2:{ destruct(YfSk en mid ev rec flag
(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ben)Call Zero)as(_&Lm).
exists ev,rec;split;[exact(proj1 Geo)|split;[exact(proj1(proj2 Geo))|]].
exact(YM9 last t ev rec End(SuffixTransfer ev rec(proj1 Geo)Lm)). }
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
apply(YdeM mid t Eq).
exact(Launch _ s en mid ev rec tail ac sk Site Kind(Yn _ _ _ _ _ _ Suffix Inner) (proj1 StE)ArsE ArE Geo Ien
(YdEl en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE(proj1 Geo)LinkE)
Call Args Floor Ben).
Qed.
End QbH9.

Module QbHA.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QAh QXn QLf Q8j QHR QajX QajV QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qk3.

Import QbGh Qid QbH9 QGt.
Theorem Yffh input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->
reached main sys driver head ->reached driver head YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
(op=244 \/op=250) ->Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s Yaq=Some(ValWord(n2w op)) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yad s ev ->evaluate(YA,s)=(None,t) ->
Yfff start bs pl rows n bo arr tx log builder msg fence first ->YFN t \/
(exists exn z,evaluate(dispatcher,Ya0 s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call Launch.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YP _ _ Cs _ _(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Drive Site)))).
pose proof(YiO driver head s t(n2w op)C Site Fetch Call)as Ds.
destruct(YaN YI YA s)as(j&W).
destruct(Yhj s t(n2w op)j C Fetch Call W)as(z&cost&Price& [(rv&Run& -> &_)|(exn&h&Fail&_)]).
2:{ right;exists exn,z;exact Fail. }
destruct(Yet8 driver head(Ya0 s(n2w op))z op rv Op C eq_refl Ds Run)as(en&last&ret&Hen&Entry&Body&End).
pose proof(f_equal(@Yy _)Entry:Yy en=Yy s)as Data.
pose proof(Yffg input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo(YKG s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (YnL s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Live)(Yen s en ev Data Buf)Body Launch)as Good.
assert(Same:Yl(set_locals(locals s)z)=Yl last)by exact End.
left;exact(YdeM last _ Same Good).
Qed.
End QbHA.

Module QbHB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qlc Q0y QbDG QbDH QqM Qx7 Qrj QaB Qn5 QbDK QbDI QbDM Qe8.
Local Example refund_quiet:evm_free YeH Ypu=true.
Proof. vm_compute;reflexivity. Qed.
Import Qpm QDx Qd8.
Lemma Yffi {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->YiG s ev rec ->
evaluate(YPE,s)=(Some(Exception evm_tag rv),t) ->YiG t ev rec.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YFx(Yux 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx(Yux 72 "reservoir")_ u t rv(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFx Ypu _ v t rv(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))refund_quiet End)as(w&Cond&Push).
pose proof(YfSh s u ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr I A)as Iu.
pose proof(YfSh u v ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(YfSi v w ev rec Mv Fr Iv Cond)as Iw.
exact(Ysl YIG w t ev rec 2 _ reject_push_effect(YQ _ _ _ _ Cond Mv)Fr Iw Push eq_refl).
Qed.
End QbHB.

Module QbHC.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Local Opaque evaluate Yi.
Import QbDN QdX QRT Qjs Qwe Qe8 QbDO QjP Qbh Qpm QDx Qd8.
Lemma Yffj {F}(s t:state 64 F)ev rec err:
mapped s ->YH ev ->YiG s ev rec ->
evaluate(snd YxF,s)=(Some(Exception evm_tag err),t) ->
YiG t ev rec.
Proof.
intros M Fr I Run.
destruct(YDo _ _ _ QCg.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v&last&Path&Here&Bind)].
{ exact(Ysm s t ev rec
(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s t _(proj1 M)Early)I). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep.
pose proof(Ysm s v ev rec
(eq_trans(eq_sym Data)Keep)I)as Iv.
assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybn in Bind,Here;rewrite Yaox in Bind,Here.
assert(Avoid:@Y83 F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YJa x vs p ls rt Look)as(-> &_).
exact(Yjw(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd7w true _ _ _ _(strlit "cm")One(strlit "child_message")Yaow launch_tail err Cv Avoid Here Bind)
as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YJa(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct(YfSp(set_locals ls(dec_clock v))mid ev rec gas bank val Cv Fr
(YM9 v(set_locals ls(dec_clock v))ev rec eq_refl Iv)Typed Body)as([m ->] &Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(Yll _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfSr site fin m err Cs Cm Tail)as Same.
apply(YM9 fin t ev rec(eq_trans Exit End)).
exact(Ysm site fin ev rec Same
(YM9 mid site ev rec eq_refl Im)).
Qed.
End QbHC.

Module QbHD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qlc Q0y QbDG QbDH Qx7 Qrj QaB Qn5 QbDF QbDI Qbh Qkl QbDK QbDM QbHB QbHC Qe8 QqM Qpm QDx Qd8.
Theorem Yffk {F}(s t:state 64 F)ev rec err:
mapped s ->YH ev ->YiG s ev rec ->
evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->
YiG t ev rec.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfSo s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YiG u ev rec).
{ apply(YfSg s u ev rec Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbh.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto. }
apply(YM9 last t ev rec End).
destruct Cases as[->| ->].
- exact(Yffi u last ev rec err Mu Fr Iu Branch).
- exact(Yffj u last ev rec err Mu Fr Iu Branch).
Qed.
End QbHD.

Module QbHE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QSo Qcg Qmw QdX Qf5 QjE Qch Qbr QaN QjP QhY QnE QeV QQC QQ QQZ QQH Qqn Qak QaG QSW Qaw QeJ QbZ QWE Qbf QAh QbF3 QbM Qfv QbGl Qn5 Qyr Qpm QDx.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem Yffl {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->
(Yad s ev/\Yet s bs pl rows count bo arr tx log builder msg fence first) ->YgT s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->Ya s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
YiG t ev rec \/
exists u last,reached root start tail u/\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last/\
(Yad u ev/\Yet u bs pl rows count bo arr tx log builder msg fence first) /\YgT u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Ypg s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YWD Scan s t:=right;injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YWD Scan s t.
- destruct p;try solve[YWD Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(YrE f)as[cost|]eqn:Price;[|YWD Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(YffA _ _ _ _ _ _ _ _ _ _ _ Price(proj1 M)Site Run)
as[Same|(mid&last&Bind&At&Body&End)].
{ left;exact(Ysm s t ev rec Same(conj(proj1 Live)(proj1 Buf))). }
destruct(YXy s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs&body&ls&rt&val&z&_&_&Call& ->);exact(YQ _ _ _ _ Call M)).
pose proof(YdFe operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfbN s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(YZz s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as[Early|(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To)].
{ left;exact(YM9 last t ev rec End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem Yffm {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YH ev ->(Yad s ev/\Yet s bs pl rows n bo arr tx log builder msg fence first) ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh(Yaz op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
YiG t ev rec \/
exists u last,reached(Yh(Yaz op))s(Yot op)u/\
evaluate(Yot op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last/\
(Yad u ev/\Yet u bs pl rows n bo arr tx log builder msg fence first) /\YgT u ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Ypg s u ev/\globals u=globals s/\Ya u(YgJ op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold Yot,YcML.
destruct(scan_message_operands 8(Yh(Yaz op)))as[q price]eqn:Cut;cbn.
destruct(Yffl(YgJ op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as[Early|(u&last&R&E&Frame&Bu&G&Hi&Gl&Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QbHE.

Module QbHF.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QkG QGT QjE Qf5 QAh QbF4 QbM Qfv QbF5 QbHE Qn5 Qpm QDx.
Theorem Yffn {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->Y8 s ->child_arena s rec ->Yjf ev rec tail ->YH root ->
(root=ev \/w2n ev+280<=w2n root) ->Ya3 s ev rec ->(Yad s ev/\Yet s bs pl rows n bo arr tx log builder msg fence first) ->Ybg s ev msg ->
Ydb s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(Yh(Yaz op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
YiG t ev rec \/
exists u last,reached(Yh(Yaz op))s(Yot op)u/\
evaluate(Yot op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\Yl t=Yl last/\
Ya u(YgJ op)(ev+n2w 240)%w/\(Yad u ev/\Yet u bs pl rows n bo arr tx log builder msg fence first) /\Y8 u/\child_arena u rec/\Ya3 u ev rec/\Ybg u ev msg/\
Ydb u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(YdEl s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(Yffm op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)
as[Done|(u&last&R&Body&Eq&Bu& (St&New) &High&Gl&Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h&f&top&Ptr&Ord);exists h,f,top;split;[unfold YaL in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdFB s u ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybg u root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybg;split;congruence. }
exact(YdEl u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QbHF.

Module QbHG.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QDB QdH QhE QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE QBp QaN QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QXn QLf Q8j QajX QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qrb Qa4 Qbe QbF2 QbB Qqj QoR Qk3 QbGi QbEP QbGj Qn5 Qaf Qaa QbT QbGk QbGn QQH QAh Qf5 Qbr QbGo QbGp QbGg QoU Qyr QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qb8 Qav Qjv QkN QbH3 QdX Qpm QDx QbHD QbHF QCD.
Lemma Yffo input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->Yaj bs tx ->
(w2n op=244 \/w2n op=250) ->
Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yot(w2n op))en ->
Ya en(YgJ(w2n op))(ev+n2w 240)%w ->
YfR en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yad en ev ->Yet en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yot(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
YiG last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
destruct(YffF(w2n op)en last exn Call Me Body)
as[Early|(pre&g&mid&Prefix&Data&Reach&Quiet&Throw&End)].
- destruct(YffV input ctxt s0 k sys head(w2n op)en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Early)
as(((_&_&S&_) &I) &Bt).
exact(conj S Bt).
- destruct(Yff5 input ctxt s0 k sys head(w2n op)en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call(proj1 Geo)(proj1(proj2 Geo))Fr Place(conj Ready Ix)Buf Key Prefix)
as((Pre&Ipre) &Bpre).
destruct Pre as(_&_&Stack&_).
apply(YM9 mid last ev rec End).
exact(Yffk g mid ev rec exn
(path_mapped _ _ _ _ Me Reach) (proj1 Geo)
(Ysm pre g ev rec(eq_sym Data) (conj Stack Bpre))Throw).
Qed.
Theorem Yffp input ctxt s0 k sys head(op:word 8)lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->Yaj bs tx ->
(w2n op=244 \/w2n op=250) ->
Yjf ev rec tail ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head(Yh(Yaz(w2n op)))en ->
YfR en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yad en ev ->Yet en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh(Yaz(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
YiG last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars&Ar&Stack&Links&ac&sk&G).
destruct(Yffn(w2n op)en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto)Me Ars Ar Geo Fr Place Stack(conj Buf Ix)Links G Body)
as[(S&I)|(u&z&Reach&Eval&End&Key& (Bu&Iu) &Au&Cu&Su&Lu&Gu)].
- exact(conj S I).
- apply(YM9 z last ev rec End).
exact(Yffo input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Geo Fr Place(Yn _ _ _ _ _ _ Site Reach)Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu))))))Bu Iu Eval).
Qed.
End QbHG.

Module QbHH.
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
Open Scope N_scope.
Import Parameters.
Import Qam QU QJ QT QN QaD QQ Qac QDS QXd Qyl Qdt Qbm QaJ QaX Qf5 QAM Qaa QdQ Qb4.
Local Opaque evaluate Yi.
Import QO5 Qn5 Q9Z QBo QeZ Qcg.

 
Import Qpm QGt QDx.
Lemma Yffq {F}(s z t:state 64 F)exn:
mapped z ->YFN z ->
evaluate(YvR,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
YFN t.
Proof.
intros M(ev&rec&Fr&Gap&L)Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in*.
destruct(Yhs caught t exn(proj1 M)eq_refl Catch)
as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YM9 z entry ev rec eq_refl L)as((Ev&Cur&Empty&Placed) &G).
pose proof(YVY entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(YdeI entry u ev rec err v M Empty Ev Cur Fr Gap Arg Body G)as Mem.
apply(YdeM u t End).
exists ev,rec;exact(conj Fr(conj Gap(conj St Mem))).
Qed.
End QbHH.

Module QbHI.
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
Import SourceSemantics Parameters.


Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 Qag Qak Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG Qbo QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c Qat QaE QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QbU Qpa QEa Qbw QbX QadX QaMh QadW Qbu QEN QadY Qbg Q9G Qadl QcN QAh QXn QEs QFc Qhz Q2H Qadj Qbf Q5l Qadp QYd Qadq QBJ QajI QajN QVk QbM Qd8 QajR QgL QG8 Q8Z QajV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q8D QajE.

Import Qs3 QCg Qqa.
Import Qa3 QcZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE QBp QaN QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QXn QLf Q8j QajX QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qrb Qa4 Qbe QbF2 QbB Qqj QoR Qk3 QbGi QbEP QbGj Qn5 Qaf Qaa QbT QbGk QbGn QQH QAh Qf5 Qbr QbGo QbGp QbGg QoU Qyr QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qb8 Qav Qjv QkN QbH3 QbH4 Qb9a QbH5 QaF Qid QdX QbH7 QbH9 QbHA QbHG QbHH QDx QGt.
Theorem quiet_dispatch_buffer input ctxt s0 k sys head a b(op:word 8)lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YL6 start ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n YG<=w2n bs ->Yaj bs tx ->
reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->
Yet a bs pl rows n bo arr tx log builder msg fence first ->
Yf86 bs pl rows n bo arr tx log builder msg fence first a ->
Yfff start bs pl rows n bo arr tx log builder msg fence first ->YFN b.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix
((ev&rec&acc&store&Fr&Lo&Gap&Stack&Memory) &v&r&_&_& (V&_) &Buf)Launch.
pose proof(proj1 Stack)as Ev;unfold YF in V,Ev;rewrite Ev in V;injection V as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound(evaluate_clock _ _ _ _ Step))as Time.
pose proof(YyG start a lower M(Qau.Yae _ _ _ D)U P Site Time)as Arena.
destruct(YffW start a lower ev rec(proj1 M)Banks U P Site Time Stack)as(top&Top&Below).
assert(Ready:YfR a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
rewrite Sp in Top;injection Top as<-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:Yjf ev rec[])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(Yffh input ctxt s0 k sys head(w2n op)a b lower ev rec[]ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr(or_introl eq_refl)Fetch Ix Ready Buf Step Launch)as[Done|[exn[z Fail]]];[exact Done|].
pose proof(YiO YA a a b(n2w(w2n op)) (proj1 Ma) (reached_root _ _)Fetch Step)as Ds.
destruct(YfZ9 YA a(Ya0 a(n2w(w2n op)))z(w2n op)exn Call
(proj1 Ma)eq_refl Ds Fail)as(en&last&Hen&Entry&Body&End).
pose proof(f_equal(@Yy _)Entry:Yy en=Yy a)as Data.
pose proof(Yffp input ctxt s0 k sys head op lower ev rec[]ev en last exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Sep Fr(or_introl eq_refl) (Yn _ _ _ _ _ _ At Hen)
(YnL a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data
(f_equal(@memaddrs _ _)Entry)(f_equal(@be _ _)Entry)Ready)
(Yen a en ev Data Buf)
(YKG a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)
Body)as Thrown.
destruct(YaN YI YA a)as(j&W).
destruct(Yhj a b(n2w(w2n op))j(proj1 Ma)Fetch Step W)
as(z' &cost&Price& [(val&Run' &_)|(err&h&Run' &Catch&_)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as<- <-.
refine(Yffq a z b exn
(YQ _(Ya0 a(n2w(w2n op)))_ _ Fail Ma)_ Catch).
exists ev,rec;exact(conj Fr(conj Gap(YM9 last z ev rec End Thrown))).
Qed.
End QbHI.

Module QkE.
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
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae.
Import QdB Qak QeV QjR Qkr QkD QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QbF Qlu Qbq Qag Qj7 QkW QiV.

Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi QPs QpU QBl Qad4 QGi Qgl QkM QbA9 Q5f QGK Qd4 QdL QBo QGQ Qnr Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA QcO Qaf Qau Qa4 Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 QaJ Qat QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz.

Import Qbc QN2 QaS Qad Qb3 QU8 QaX Qc4 Qj8 Qfb QAf QcZ QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP Qet QbDP QFh QkN QgA Qav QbY Qba Qh7 Qqx QbB Qcz Qai QG Qaa Qaj QQ QaE Qzg QeN QqG.
Import SourceSemantics.
Import QdU Qdt Qac Qaw QfG QgM QaP Qoe Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qoy QdB Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qcg Qd4 Qqm QkD QpU QaU QeV QjR QaF.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qjd Qel Qbg Qbw QbD6 QbCx QbAJ QyK Qhw Qm6 Qa2 Qbq QJs Qj8 Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QbM QeF QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq QbZ QwC QCD QDB QhE QDw Qa5 Qfi Qcp QbDQ QaiI QBc Qfv Qb3z QbDS QiU QbDT Qxm QjU Q48 Qjt QbDV Qj4 QqG QBp Qk4.


Import QbEQ QbEP QAM QdQ QaE Qcm Q3k Qc4 Qpd Qb8 QIg QUL QYE QJN QAt Qh7 QxX QSN.

Import QKI QnH QmS Q5m QTS QbDb QSk Qaz Qnt QTL QCi Qcz Qnz QE0 QCZ QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv QMT QO1 QadS QsJ QDa QEk QbBO QoA Qsk QU8.

Import QFh Qcy Qh9 QAC Qmi QW4.

Import QNg QmD QlN Qmr Qkh QkS QNf Qb7 Qdv QdG QbAw QbAv.

Import QlL QMS QuA Qnc Qda QAf QoQ QiT Qgp Qkg Qqi QaO Qa6 QBk.

Import Qeh QAe Qyl Qdt QkY QaZ.

Import QQN Qwg.

Import Qq7 Ql5 Qa1.

Import QbT QaM Qy3 QkN QbDX QRN.

Import QzA QWH Qyy QAw QVT QRq QdM QaH.

Import QbEM QbDP QbDW QbEN QoB QLR Qj3.


Import Qzg QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz QbDK QFZ Qa62 QcA QbDI QqM Q0Z QJs.


Import Qyx Qav QbM Qk5 Qon QhY Qkd Qx6 Qi7 QhP Qh2 Qa2 QDW QoU QbDM QbDC.

Import MessageFields Qn5 Qlc QdB QN6 Qk1.
Import QbDN Qjs QbDO Qpm QDx Qd8 QyK QjE QaN Qog Qay Qe8 Qel QaKt Q2y Qa7b.


Import QRT QqE Qwe Qa9c QC2 QlW QjP QxQ Qbr QbEO QqH Q7S QQ1 QcK QaB Qbi Qbh.


Import Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qph Qky QbD QLN QdU QxI QxO Qgu QbI QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qbe QqN Qd1 QNZ Qps Qjo QhB.


Import Qbu Qrg QbX Qkn Qa9S QnV Qa9T.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QpO Qc0 Qjv Qd9 QaG QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7 QQu Q2t QBX Qa61 Q5L QBW QbY QBu.

Import QD5 Q3O QbES QT3 QJd QbET QVy QbEU QXU.

Import QbEV QbEW Qke QGL QdL QI8 QjK Qig QIu QaK QaD Qbc QdX QdH Qacq QadB QadC QadD QdP QUx Qax QaAD QbU Q6j Qaqx QtM Qqx Qj8 QgA Qro Qqm QXx Qbg Qde QbBw QbBb Q7F Qrs QaMi Qkw QaS.

Import QbDa QbCU Q4m QgF QkM QbCO Qd3 Qgy QUy Qb3 QDS QwH QcQ Qmz QaR QeN Qet Qfb QbP QIi QuC Qxa QdJ Qjp QdE QhQ QQ QG QN QT Qaj Qau QJ Qad Qae.
Import QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qd4 Qcg Qa3 Qo2 Qiu QY Qap QZ Qbn Qbw Qab Qaa Qac Qag Qak Qat Qam QU Qah ProtectedGlobal QaF QaJ QaX Qaf QaU Qbm Qas Qb4 QaP Qbx Qch Qao.
Import Qb4A QPb QwG QPM QoN QfN QN2 QGK Qkm Qaq QiP QVx QiD Q1X Qb7X Qbj QbEt QbEu QbEv QQT QWI.
Import ffi.
Import QBu QbU Qwr Qsg QxS QU Qbm QaD QGE Qvf Qep Qfa Qta Qc0 Qa6 QBW QBX QFt QGd QjQ Qye QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY QGx Qnu QIs QzB Qxi QeZ QaJ QqN Qbi.

Import Qbu QbX QqR QcP QDY QnV QjH Qmp QMH QPY Q1W QvI QacJ QaZX Q8M Qde Qcn QaEy Qfc Qiw QLE QTJ Qjt QjU QaqR Qd9 QU6 QVF QkS QY QG Qiy Ql9 Qai Qah Qce Qb7 QJ Qaf QT QN Qaj QbI Qau Qap QdO QaL QaF Qaa Qac Qro QKL QL9 Qk1 QN6 Qqm Qcz Qav Quj Qda QcO Qg7 QgN QgH Qd4 Qam QZ Qak QQ QbF Qbn QPK Qab QbE QaG QaK QbZ QnO Qgy QaU Qt7 Qag Qeh Qay QI2 QcZ QbT QlL QwJ QdP Qbq Qbg QcD Q1l QaM Qao Qbw Qjy QmD QNg QbEw QbBO QfN QsJ QbDT QRN QiP QwM Qdk Qkg Qnc QaE QdK QaqS Qj4 QdG QU8 Qiu QwG Qet QkN Qcm Qcg Qb3 Qcy Qh9 QkA QbB Qbe Qa4 QFh QaX Qb4 Qat QWI QeN Qzg Qba QaA Qbs Qcr Qf3 Q2G QbG Qcl Qpd Qfv QgL.
Import alignment.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX QN QT QJ Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QG QbE QbH QfC Qay QQ Qam Qa1 QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qdy Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG QcW QSJ Q7m Q5P Qf8 QYN QiW Qap QhE Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Q1c QXy QwP Qr2 Qgr QM8 Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QpC Qgl QhR Qc0 Qbn Qba QwW QBz Qmd QiG QaK QaG Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qbh QCD QDB QdH QiU QDw Qfi Qcp.



Import QYd Qadq QBJ QajI QajN QVk QajR QgL QG8 Q8Z.


Import Q8D QajE.

Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE QBp QaN QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QXn QLf Q8j QajX QbM Qiz Qajn QajW.

Import QbF1 QAX Qfv QZA QaL QaE Qat Qbm Qb4 Qcg QO5 Qiu QaJ QaX Qd8 Qrb Qa4 Qbe QbF2 QbB Qqj QoR Qk3 QbGi QbEP QbGj Qn5 Qaf Qaa QbT QbGk QbGn QQH QAh Qf5 Qbr QbGo QbGp QbGg QoU Qyr QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qb8 Qav Qjv QkN QbH3 QbH4 Qid QGt Qb9a QbH5 QaF Qpd QbH6 QakQ Qwb Qi2 Qps Qcm Qjo QaD QbHI.

Import QGL QbEt QbEv.
Import words alignment.
Import Ast HostMemory.
Import Qb1z Qau Qan Qaj Qu4 QbL Qfd Qaa QdF Qqd Qbp.

Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU QZ QY Qdp QfK Qgf Qg0 Qi9 QBI Qdz QdM Qgj Qc6 QaG Qqr QpF Qdj QfB Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qah Qve Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj.

Import Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qar.
Import Base.
Import panSem.

Import Qais QMI QdF QQl Qdv Qjb Qnd Qh8 QVR.


Import QaV Qgo Qai QfD Qg5 QgX.
Import Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 QbN Qaj QcT Qey QbQ Qd2 Qdp QG Qc6 QdS QeK QcC Qek Qau Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn QhC Qhx Qhy Qge QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe QeR Qes Qf3 QaC QbA Qdc Qdz QFL QCb.

Import QcW.


Import QEN QbU Qpa QEa Qbw QDq QRZ QS6 QeP QcN QbG QbZ QaF Qadb Qb9 QUT Qfi QpK Qadc QjI QHk QzW Qacx Qte Qacy QfB QuD.


Import Qaw.

Import QaB QU QQ QnT Qab QJ Qac Qno QfL QhZ Qb2 Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import Qaam Qacu Qbz.

Import Qoh QPZ Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun Qaz Q1c QwP Qr2 QMe.

Import QOs Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw QCJ QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK Qg6 QUm QsN QWF Qgr Qbj Qbp QPD Q47 QR1.
Import extra.
Import Qag QcD QaP QaO QbJ QaG QZ QgT Qfl QdT Qdd QaK Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QiO QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qak Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qa9 Qan Qab Qdi Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj Qbp QUm QWF.

Import QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw QZA QN QT Qae Qad Qbf QBb QsS Qfo Qam Qxo QzF Qc5 QbL QaB QaS Qah QHj Q2Q Q1w Qfg Qdo Qvp Qaf QG Qau QQ QacR Qbw QJ QaN QaD Qaw Qac QU Qb9L Qb9K QOh QgB Qqd QOd QbT.
Import option.

Import Qa3 ProtectedGlobal Qdk QaL Qag QaE.
Import Qyp Qaj8 QJ8 Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl QjX QmN QG.


Import QfQ QfM Qsh Qbv QbX Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qad QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN Qam QaS Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QR3 QPM Qet Q0Z Qu1 QeN QoN QEk QaR Qbp Qae QbJ Qjd QCd Qel Qng QUX Qh2 Qx6 Qi7 Qaa QlH.

Import Qa1 QXS Q0Q Q1a Qah Qaqc QHS Qaqd QGQ Qzm Qc4 Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QY Qe3 QdQ Qr6 Qb7 QaL Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ QnO QGe Qac QaB Qay Qam Qnr QaJ QeF Qab Qps QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QbBs QbC6.
Import Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU QdX QhP QqB QbM QdH QaF QQ Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7.
Import list.
Import QbCr QqB QbCs QbCt QbCu QTj QUy Qb3 Qbw QAt Qcu Qet Qfb.

Import QwG QPM QN2 Qk2 QqA QIT QFQ Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW QoW.



Import QpO.


Import Qhq QfU.

Import QX0 Qk4 QQt.


Import Q1G Qnc.

Import Q3j Q0P QQk Q2W.
Import QOF Q3G Q2a QYn QX3 Qda ProtectedGlobal.


Import QjH Q0s QMH QhR QbZ Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLE QTJ QLI Qf0 Qb9y QYC Qy0 QbK Qdo Qgh Qib QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe QGK Qb9h QbA2.

Import Q2f QbP Qcr QaC QgO Qab Qbs Qgr QiX Qbj QcF Qdc Qa5 Qfi Qn6 Qd5 QbA8 QRG QAw QWH QVx Qpt QaX QaS QsJ QEk QDa Qpd QmS QoA QiP QiU Qgp Qa3 Qbz QbF Qmi Qgu Qsk QU8 Qag QbAB Qgy Qf4 Qxi Qd3 QdG QaU QbBO QlL Qah QkT Qce Qu1 Qbp QbAO QbAN QbI QbA6 QOK QaR QwI QeX Qmk QgM QgT Qgv Qn8 Qbf Qa0 QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qsp Qxy QaCj Qlt QyE Qec Q5s QRq QcI Q58 Q5e QaBh QaO QSs QFs QPb Qkm QoN QeN Q1X QfN Qyy QU QaZ Qaw Qig Qay QbD QdU Qdt QcK Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll QFo QvU.


Import Qdy Qr4 QjW QV7 QeZ QaA Qbd QY QjI QM8 Qg6 QaH Qbb Qac Qb9 QbQ QaI Qaq Qas QaQ Qad Qbt QaW QeP Qcp QbEX QPD Qxe QbJ Qfd QeI QgL Qad5 Qcg Qgw Qsg QD8.

Import Qaj QG Qiu QVw Qdh Qnk Qwe QbEr Qbn Qa6 Qan Qai QbH Qav Qyr QakH Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi QN Qk5 QJ Qa7 Qbi.

Import QD5 QQ1 QT3 QJd QXU QbEU QCd Qjl QbEs Qn5 Q0R QqH Qke QbT QbB QDx Qpm QRR Qak QGt Q2u Q2I Qae QVk Qid Q8H QdX Qi2 QIK QIf QdH Qb9a QO5 Qqj Qfv QakQ QoR Qwb.
Open Scope N_scope.
Import Qpd.
Local Opaque Yi guestAst evaluate dispatcher.

 



 



 



Import Qfb Qyr.
 
Lemma YeV {F}(s:state 64 F)ev rec:
Yay s ev rec ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\w2n sp<=w2n rec.
Proof.
intros((_&_&_&base&height&cap&fp&top&_&_&_&_&_&_&_&T&_&Low&Gap&_) & (b&c&top' &_&_&T' &Below&_) &_).
rewrite T in T';injection T' as<-.
exists top;split;[exact T|lia].
Qed.

 
Theorem Yffr input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_selfbalance)h ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
rj_inv h ev rec tail l bs tx msg fence first h ->
Yed h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/
forall en,reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en ->Yd5 en bs tx target) ->
evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root N Lim Ptr Target Live IS Sponge U P TK Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ytq,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Ytc h mid h root stack ev rec tail l bs tx msg fence first Ytq 2 _ eq_refl Ms N Live Fee);destruct o;exact Good||contradiction. }
pose proof(Ytc h mid h root stack ev rec tail l bs tx msg fence first Ytq 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(YqG Ytq h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YQ _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yj mid ev 112=Word cm).
{ unfold Yj;rewrite(Y8X h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid cm 32=Word target).
{ unfold Yj;rewrite(Y8X h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHy]balance_tail)in*.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHy])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(Yfau mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHy](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(YjU mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Yji mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Key:Yd5 en bs tx target).
{ destruct TK as[Lo|[(Hi&Fit)|Gen]].
- exact(YdfM en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo).
- left;exact(conj Hi Fit).
- exact(Gen en GetAt). }
destruct(YfZ en bs tx target(proj2(proj2(proj1(proj2 ISe))))Key)as(Kp&Kb).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya6 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1(proj1(proj2 ISe)))Sponge target Kp Kb Ka Spen SpLo SpRec)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as<- <-.
refine(Yji fin _ h root stack ev rec tail l bs tx msg fence first N _ _);[reflexivity|].
apply(Ytc last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 o eq_refl(YQ _ _ _ _ Body Mm)N
(Yji z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(YhN(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.

 






 
End QkE.

Module QbHJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj.

Import Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qar.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbd QcF Qbs Qbj QaI Qaq Qas QaQ Qad Qbt QaW Qae.
Import SourceSemantics Parameters.
Import Qcw Qcv Qah Qau Qan Qaj Qdy QaM Qais QfQ QQ QcB Qai Qaf Qao QJ Qcq QMI QaI QN QdF QG Qad Qgm Qkc Qf7 Qae Qgg Qaq.
Import SourceSemantics.
Import QQl Qcw Qj0 QcB Qdv Qjb Qnd Qh8 QVR QcF Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq QaI Qfi QlS Qbp.
Import Ast HostMemory.
Import Qb1z QaB QT QU Qau Qan Qaj Qu4 QQ Qab QbL Qgr Qac Qag QJ Qfd QgB Qaa Qbj QaI QN QdF Qqd QG Qad Qbp Qae Qam.
Import asm.
Import Qat QaE QpC Qgl Qak Qa1 QhR Qc0 Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qaa Qav QcA QgM Qaj Qgp QiT QbF QnE QG QbI QCg Qqa QtD QEr QDF QCq.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qah ProtectedGlobal.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw QDq QRZ QS6 QeP QcN QbG QbZ QaF Qadb Qb9 QUT Qfi Qbb QpK Qadc QjI QHk QzW Qacx Qte Qacy QfB QuD.


Import Qbd QY QZ QaH Qaw Qas Qad QaW Qcp QSK QaB QT QU QQ QnT Qab QJ Qac QN QaQ Qae Qno Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import Qaam Qacu Qbz Qail Qoh Qaid Qaih QPZ QaA Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK Qg6 QUm QsN QWF Qgr Qbj Qbp QPD Q47 QR1.
Import extra.
Import Qag QcD QaP QaO QbJ QaG QZ QgT Qfl QdT Qdd QaK Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QiO QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qak Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qa9 Qan Qab Qdi Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj Qbp QUm QWF.

Import QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw QZA QN QT Qae Qad Qbf QBb QsS Qfo Qam Qxo QzF Qc5 QbL QaB QaS Qah QHj Q2Q Q1w Qfg Qdo Qvp Qaf QG Qau QQ QacR Qbw QJ QaN QaD Qaw Qac QU Qb9L Qb9K QOh QgB Qqd QOd QbT.
Import option.

Import Qa3 ProtectedGlobal Qdk QaL Qag QaE.
Import Qyp Qaj8 QJ8 Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3 QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qa1 Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl QjX QmN QG Qaj Qau.


Import QfQ QfM Qsh Qbv.
Import QbX Qaf Qbu ProtectedGlobal.
Import Qah Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN Qam Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QdU Qdt Qaw QfG QgM QaP Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qad QaCn Qae QeX Qlw Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import Qb9s Qb9v Q68 Q1A QbA6 Qib.



Import Qi3 Qjq QaL QkF QcW.


Import Qhz Qa8 QhL QeY Qlu QkW QiV.

Import QdH QQC QSo.

Import QUU QU7 QVb Qi8.

Import Qkf Qeo QxW QV9 QVu QIu QpC QPs QI8.

Import Qmw Qae6 QSp QSy Qkr Qad4 QGi QkD QpU.




Import Qbp.




Import QJa QJe QII QK3 QqB QKy QlJ.



Import QXS Q0Q Q1a Qaqc Qaqd QVx Qbd QaW QaA Qbb QaI Qd5 Qbj QR3.

Import QbCw Qiw QbD7 QbCy QCd QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 QlH QUX QbDA Qu1 QbDF QbDJ QbDL Q0y Qx7.

Import QbDK QFZ Qa62 QbDI QqM Q0Z.


Import Qon QhY Qkd Qx6 QhP Qh2 QDW QbDM.

Import Qn5 Qlc QbDN Qjs QbDO Qpm QDx QbA9 Q5f QdL.

Import QGQ Qnr Qzm Qrb QwR QwY QnO QbZ QHS QNm QA5 QJp QkA QcO Qa4 QHT QO6 QN4 Qym QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qd3.


Import QjZ Qkm Qaq QbB Qai.

Import QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QbDT Qxm QjU Q48 Qjt QbDV Qj4 QqG QBp Qkl Qk4.


Import QbEQ QbEP QAM QdQ Qat QaE Qcm Q3k Qc4 Qpd Qb8 QIg QUL QYE QJN QAt QxX QSN.

Import QnH QbDa Q4m QaR QmS Q5m QTS QbDb QSk Qaz QTL QCi Qcz Qnz QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 QMT QoU QO1 QadS QiP QsJ QDa QEk QGK Qad QbBO QoN QoA Qsk QU8.

Import QFh Qcy Qh9 QAC QN6 Qmi QW4 Qgy QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QdG QbAw QbAv.

Import QlL QMS QuA Qnc Qda QAf QoQ QiT Qgp Qkg Qqi QaO QBk Qj7.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import Qq7 Qa1 MessageFields.

Import QbT QaM Qy3 QfN QkN QbDX QRN.

Import QN2 QzA QWH Qyy QAw QVT QRq QdM QaH QaS Qae QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 Qk5 Qet.

Import Qzg QjE QaN Qog Qay Qe8 Qel QaKt Q2y Qa7b.


Import QRT QqE Qwe Qa9c QC2 QlW Qch QjP QxQ Qbr QbEO Q7S QQ1 QcK QaB Qbi Qbh.


Import Qvg QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu QbI QEW QOa Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 QNZ Qps Qjo QhB Qac.

Import QaU Qah Qrg QbX Qkn Qa9S QnV Qbm QaJ Qa9T.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y QiN QbU QpO Qjv QLD Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7 Qa3 QQu Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O QbES QT3 QJd QbET QVy QbEU QXU QbEV QbEW Qke Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QY Qe3 QdQ Qr6 Qb7 QaL Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ QnO QGe Qac QaB Qay Qam Qnr QaJ QeF Qab Qps QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QbBs QbC6.
Import Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU QdX QhP QqB QbM QdH QaF QQ Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7.
Import list.
Import QbCr QqB QbCs QbCt QbCu QTj Qgy Qd3 QUy Qb3 Qbw QAt Qcu QeN QaR Qet QbP Qfb QDa QiP QsJ QGK QwG QPM QoN QfN QN2 Qk2 QqA QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qe5.

Import QjK QpO.

Import QhR Qim Qav Qhq Qig QaP QfU.

Import QcZ QX0 Qk4 QQt QFo Qgp QaD Q1G Qnc QTJ.

Import Q3j QaS QT QN QU QY Q0P Qaw QTe QQk Q2W QaG QaK Qnu Qak QQ Qa6 Qap QZ.
Import QOF Q3G Q2a QbF QbK QbZ QYn QX3 Qda ProtectedGlobal Qa3 Qac.
Import QJA QKS Qyy QYO QAw.
Import ffi.
Import QBu Qwr QxS QGE Qvf Qep Qfa Qta QBW QBX QFt QGd QjQ Qye QiN QF9 QFR Qgn Qi8 QbY QGx QIs QzB QqN.



Import QqR QcP QDY QnV Q0s Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLI Qf0 Qb9y QYC Qy0 QbK Qgh QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe Qb9h QbA2.

Import Q2f QgO QiX.


Import Qn6 Qd5 QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS QoA.


Import Qmi Qsk QbAB Qf4 Qxi QkT Qu1 Qbp QbAO QbAN QbA6 QOK QwI QeX Qmk QgT Qgv Qn8 QiZ Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI Qoe.

Import Qxy QaCj Qlt Qec Q5s QRq Q58 Q5e QaBh QaO QSs QFs Qyy QR4 QRt QSd QvH QSe Qys QLq Qgf Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QgD QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QeT QWm QWb QoX QDq QfB QpK QW9 QV3 QW0 Ql2 QabT QRZ QfK QXI Q3h QUT QabZ Qabd Qaba Qib Qdo QbEV QbEW QdL QI8 QIu Qbc Qacq QadB QadC QadD QUx QaAD Q6j Qaqx QtM Qqx Qj8 QgA QXx QbBw QbBb Q7F Qrs QaMi Qkw.

Import QbDa QbCU Q4m QgF QkM QbCO Qd3 QUy QDS QwH Qmz QaR QbP QIi QuC Qxa Qjp QdE QhQ QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qo2 Qb4A QPb QPM QoN QN2 QGK Qkm QVx QiD Q1X Qb7X QbEu QQT.

Import QjH Qmp QMH QPY Q1W QvI QacJ QaZX Q8M Qde Qcn QaEy Qfc Qiw QLE QTJ Qjt QjU QaqR Qd9 QU6 QVF QkS.

Import Qiy Ql9 Qce Qb7 QdO Qro QKL QL9 Qk1 QN6 Qqm Qcz Quj Qda QcO Qg7 QgN QgH Qd4 QPK QnO Qgy QaU Qt7 QI2 QlL QwJ QdP Qbq Q1l Qjy QmD QNg QbEw QbBO QfN QsJ QbDT QRN QiP QwM Qdk Qnc QdK QaqS Qj4 QdG QU8 QwG Qet Qb3 Qcy Qh9 QkA QFh QWI QeN Qzg Q2G QbG QIl QPZ QaV Qgo QfD Qg5 QgX Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QbE QfC Qam Qa1 Qag QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QbN Qab QcT Qey Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qaz Qfx Qfe Qca QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ Qb2 Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG QcW QSJ Q7m Q5P Qf8 QYN QiW QhE Q7J Q8k QwC QYU Q6i Q7K Qun Qbj Q1c QXy QwP Qr2 Qgr QWF QOs QUm QO4 Q8I Q7L Q8N Q8Y Q9c QpC Qgl QhR Qc0 Qba QwW QBz Qmd QiG Qa0 Qog QqM Ql5 Qkl QnE Qq7 QcD QBN Qk4 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QoQ Qkg Qbh QCD QDB QiU QDw Qfi QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk QBp QkG QGT QjE.

Import QYd Qadq QBJ QajI QajN QajR QG8 Q8Z.


Import Q8D QajE.

Import Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU QEN QadY Qbg Q9G Qadl QcN.

Import QEs QFc Qbo Qhz Q2H Qadj Qbf Q5l Qadp QXn QLf Q8j QajX QbM Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA QaL Qb4 QaJ QaX Qd8 Qrb Qa4 Qbe QbF2 Qk3 QbGi QbEP QbGj Qaf Qaa QbGk QbGn QQH QAh Qf5 QbGo QbGp QbGg QoU QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qb8 Qjv QkN QbH3 QbH4.

Import QbH5 QaF QbH6 Qps Qcm Qjo QbHI.

Import QGL QbEt QbEv QU QaZ Qaw Qig Qay QbD QdU Qdt QcK Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll QFo QvU.


Import Qdy Qr4 QjW QV7 QeZ QaA Qbd QY QjI QM8 Qg6 QaH Qbb Qac Qb9 QbQ QaI Qaq Qas QaQ Qad Qbt QaW QeP Qcp QbEX QPD Qxe QbJ Qfd QeI QgL Qad5 Qcg Qgw Qsg QD8.

Import Qaj QG Qiu QVw Qdh Qnk Qwe QbEr Qbn Qa6 Qan Qai QbH Qav QakH Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi QN Qk5 QJ Qa7 Qbi.

Import QD5 QQ1 QT3 QJd QXU QbEU QCd Qjl QbEs Qn5 Q0R QqH Qke QbT QbB QDx Qpm QRR Qak QGt Q2u Q2I Qae QVk Qid Q8H QdX Qi2 QIK QIf QdH Qb9a QO5 Qqj Qfv QakQ QoR Qwb Qpd Qfb Qyr.
Open Scope N_scope.
Import QzR Qnw QR1 QkE.
Local Opaque Yi guestAst evaluate.

 
Theorem Yffs {F}(en z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first owner row r hp key value ret:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->mapped en ->
List.In row(owner_rows owner) ->Yj en(owner_record owner bs tx msg)(record_offset row)=Word(Yx r) ->
YaP en hp r ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) ->
Ya en(strlit "t")(Yx r) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx& (owns&Rt&Res) &Ox)RM Men Member Field Row Hp Al Lim Sup T K V Run.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(Yqu en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yf5c en z bs pl rows n bo arr tx log builder msg fence first O owner row r hp key value ret RO BsR TxR MsgR Member Field Row Hp Al Lim Sup Men T K V Run)
as(stop&target&Hs&Span&_&_&_&ROz&KeepO).
pose proof(YK2 en z hp r key value ret(proj1 Row)Hp Lim Men T K V Run)as HighL.
change(w2n Yz)with scratchStart in HighL.
destruct(YoS en z hp ret Men Hp Al Lim Run)as(Gl&_).
pose proof Lx as(Sx&Px&_).
destruct(YeV en ev rec Sx)as(sp&Sp&SpLo&SpRec).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros a A;apply HighL;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YB b len a ->memory z a=memory en a)
by(intros b len a Ob _ Cw;exact(KeepO b len a(or_introl Ob)Cw)).
pose proof Px as(Act&Tl&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r0/\YBF en p r0).
{ intros p r0[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(YeK en ev rec Act))).
- destruct(Ylv _ _ _ _ _ N p r0 I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(YeK en p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yj en p 136=panSem.Word tab ->
w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite Tb in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&O5);lia. }
destruct(YQL en ev rec tail Px)as(hp0&Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;apply Gl;cbn[frame_keys YwR List.map List.In]in Ik|-*;tauto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
split.
- apply(YfZx en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+intros low(h1&H1&L1);exists stop;split;[exact Hs|unfold Yo in Hp,H1;rewrite Hp in H1;injection H1 as<-;lia].
+intros a A;destruct(YyB en ev rec hp0 a(YeK en ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
*destruct(YJo en ev rec hp0 a(YeK en ev rec Act)Fe Hp0 A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists O;split;[exact ROz|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yj en p 136=panSem.Word tab)by(unfold Yj in*;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YBJ en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob&Mb);exact(conj(or_introl Ob)Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yq by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.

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
Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbo QaB QgB Qii QaH Qak QadZ QDr Qadj Qadk Qada Q9G QbM Qd8 QOs QO4 Qgr Qaz QgL QG8 QVB Qr2 QeI QajT QajU QgD.

 



Import QmG.
 



Import QSK QWc.
 
Theorem Yfft {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r hp addr ret:
nested_frames root stack((ev,rec)::tail) ->YH ev ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau r=20 ->
w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->YbW s bs tx ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\YbW t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(Ien:rj_inv o ev rec tail l bs tx msg fence first en)by exact(Yji s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix).
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YJF tab(array_order(table_arrays_at r))(YcZ(table_arrays_at r))addr hp(Yau r))by(right;rewrite Bytes;exact(conj Hi Fit)).
pose proof(Yffs en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
N Ien RMen Men(or_introl eq_refl)S152(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup eq_refl eq_refl eq_refl SetCall)as Ifin.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YdGC en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
RMen(or_introl eq_refl)S152(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)
as(stop&target&_&_&_&_&_&RMfin&_).
pose proof(Ydej en fin bs pl rows n bo arr tx log builder msg fence first(Yx r)addr(n2w 1)rv RMen
(YdM s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Yji fin t o root stack ev rec tail l bs tx msg fence first N FrT Ifin)|split].
- exact(Ycl fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(YdM fin t _ _ FrT Ifn).
Qed.

 
Theorem Yffu {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r hp addr c ret:
nested_frames root stack((ev,rec)::tail) ->YH ev ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau r=20 ->
w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->YbW s bs tx ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\YbW t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
enough(G:rj_inv o ev rec tail l bs tx msg fence first u/\Yam u bs pl rows n bo arr tx log builder msg fence first/\YbW u bs tx).
{ destruct G as(G1&G2&G3);split;[exact(Yji u t o root stack ev rec tail l bs tx msg fence first N EndFrame G1)|split];
[exact(Ycl u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(YdM u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfft en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr
(Yji s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152
(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(YdM s en _ _ eq_refl Idx)WCall)as(I1&I2&I3).
split;[exact(Yji fin u o root stack ev rec tail l bs tx msg fence first N Inner I1)|split];
[exact(Ycl fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(YdM fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Ix(conj RM Idx)).
Qed.
End QbHJ.

Module QjA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj.

Import Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qar.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbd QcF Qbs Qbj QaI Qaq Qas QaQ Qad Qbt QaW Qae.
Import SourceSemantics Parameters.
Import Qcw Qcv Qah Qau Qan Qaj Qdy QaM Qais QfQ QQ QcB Qai Qaf Qao QJ Qcq QMI QaI QN QdF QG Qad Qgm Qkc Qf7 Qae Qgg Qaq.
Import SourceSemantics.
Import QQl Qcw Qj0 QcB Qdv Qjb Qnd Qh8 QVR QcF Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq QaI Qfi QlS Qbp.
Import Ast HostMemory.
Import Qb1z QaB QT QU Qau Qan Qaj Qu4 QQ Qab QbL Qgr Qac Qag QJ Qfd QgB Qaa Qbj QaI QN QdF Qqd QG Qad Qbp Qae Qam.
Import asm.
Import Qat QaE QpC Qgl Qak Qa1 QhR Qc0 Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qaa Qav QcA QgM Qaj Qgp QiT QbF QnE QG QbI QCg Qqa QtD QEr QDF QCq.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qah ProtectedGlobal.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw QDq QRZ QS6 QeP QcN QbG QbZ QaF Qadb Qb9 QUT Qfi Qbb QpK Qadc QjI QHk QzW Qacx Qte Qacy QfB QuD.


Import Qbd QY QZ QaH Qaw Qas Qad QaW Qcp QSK QaB QT QU QQ QnT Qab QJ Qac QN QaQ Qae Qno Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import Qaam Qacu Qbz Qail Qoh Qaid Qaih QPZ QaA Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK Qg6 QUm QsN QWF Qgr Qbj Qbp QPD Q47 QR1.
Import extra.
Import Qag QcD QaP QaO QbJ QaG QZ QgT Qfl QdT Qdd QaK Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QiO QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qak Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qa9 Qan Qab Qdi Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj Qbp QUm QWF.

Import QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw QZA QN QT Qae Qad Qbf QBb QsS Qfo Qam Qxo QzF Qc5 QbL QaB QaS Qah QHj Q2Q Q1w Qfg Qdo Qvp Qaf QG Qau QQ QacR Qbw QJ QaN QaD Qaw Qac QU Qb9L Qb9K QOh QgB Qqd QOd QbT.
Import option.

Import Qa3 ProtectedGlobal Qdk QaL Qag QaE.
Import Qyp Qaj8 QJ8 Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3 QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qa1 Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl QjX QmN QG Qaj Qau.


Import QfQ QfM Qsh Qbv.
Import QbX Qaf Qbu ProtectedGlobal.
Import Qah Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN Qam Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QdU Qdt Qaw QfG QgM QaP Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qad QaCn Qae QeX Qlw Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import Qb9s Qb9v Q68 Q1A QbA6 Qib.



Import Qi3 Qjq QaL QkF QcW.


Import Qhz Qa8 QhL QeY Qlu QkW QiV.

Import QdH QQC QSo.

Import QUU QU7 QVb Qi8.

Import Qkf Qeo QxW QV9 QVu QIu QpC QPs QI8.

Import Qmw Qae6 QSp QSy Qkr Qad4 QGi QkD QpU.




Import Qbp.




Import QJa QJe QII QK3 QqB QKy QlJ.



Import QXS Q0Q Q1a Qaqc Qaqd QVx Qbd QaW QaA Qbb QaI Qd5 Qbj QR3.

Import QbCw Qiw QbD7 QbCy QCd QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 QlH QUX QbDA Qu1 QbDF QbDJ QbDL Q0y Qx7.

Import QbDK QFZ Qa62 QbDI QqM Q0Z.


Import Qon QhY Qkd Qx6 QhP Qh2 QDW QbDM.

Import Qn5 Qlc QbDN Qjs QbDO Qpm QDx QbA9 Q5f QdL.

Import QGQ Qnr Qzm Qrb QwR QwY QnO QbZ QHS QNm QA5 QJp QkA QcO Qa4 QHT QO6 QN4 Qym QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qd3.


Import QjZ Qkm Qaq QbB Qai.

Import QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QbDT Qxm QjU Q48 Qjt QbDV Qj4 QqG QBp Qkl Qk4.


Import QbEQ QbEP QAM QdQ Qat QaE Qcm Q3k Qc4 Qpd Qb8 QIg QUL QYE QJN QAt QxX QSN.

Import QnH QbDa Q4m QaR QmS Q5m QTS QbDb QSk Qaz QTL QCi Qcz Qnz QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 QMT QoU QO1 QadS QiP QsJ QDa QEk QGK Qad QbBO QoN QoA Qsk QU8.

Import QFh Qcy Qh9 QAC QN6 Qmi QW4 Qgy QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QdG QbAw QbAv.

Import QlL QMS QuA Qnc Qda QAf QoQ QiT Qgp Qkg Qqi QaO QBk Qj7.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import Qq7 Qa1 MessageFields.

Import QbT QaM Qy3 QfN QkN QbDX QRN.

Import QN2 QzA QWH Qyy QAw QVT QRq QdM QaH QaS Qae QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 Qk5 Qet.

Import Qzg QjE QaN Qog Qay Qe8 Qel QaKt Q2y Qa7b.


Import QRT QqE Qwe Qa9c QC2 QlW Qch QjP QxQ Qbr QbEO Q7S QQ1 QcK QaB Qbi Qbh.


Import Qvg QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu QbI QEW QOa Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 QNZ Qps Qjo QhB Qac.

Import QaU Qah Qrg QbX Qkn Qa9S QnV Qbm QaJ Qa9T.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y QiN QbU QpO Qjv QLD Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7 Qa3 QQu Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O QbES QT3 QJd QbET QVy QbEU QXU QbEV QbEW Qke Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QY Qe3 QdQ Qr6 Qb7 QaL Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ QnO QGe Qac QaB Qay Qam Qnr QaJ QeF Qab Qps QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QbBs QbC6.
Import Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU QdX QhP QqB QbM QdH QaF QQ Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7.
Import list.
Import QbCr QqB QbCs QbCt QbCu QTj Qgy Qd3 QUy Qb3 Qbw QAt Qcu QeN QaR Qet QbP Qfb QDa QiP QsJ QGK QwG QPM QoN QfN QN2 Qk2 QqA QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qe5.

Import QjK QpO.

Import QhR Qim Qav Qhq Qig QaP QfU.

Import QcZ QX0 Qk4 QQt QFo Qgp QaD Q1G Qnc QTJ.

Import Q3j QaS QT QN QU QY Q0P Qaw QTe QQk Q2W QaG QaK Qnu Qak QQ Qa6 Qap QZ.
Import QOF Q3G Q2a QbF QbK QbZ QYn QX3 Qda ProtectedGlobal Qa3 Qac.
Import QJA QKS Qyy QYO QAw.
Import ffi.
Import QBu Qwr QxS QGE Qvf Qep Qfa Qta QBW QBX QFt QGd QjQ Qye QiN QF9 QFR Qgn Qi8 QbY QGx QIs QzB QqN.



Import QqR QcP QDY QnV Q0s Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLI Qf0 Qb9y QYC Qy0 QbK Qgh QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe Qb9h QbA2.

Import Q2f QgO QiX.


Import Qn6 Qd5 QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS QoA.


Import Qmi Qsk QbAB Qf4 Qxi QkT Qu1 Qbp QbAO QbAN QbA6 QOK QwI QeX Qmk QgT Qgv Qn8 QiZ Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI Qoe.

Import Qxy QaCj Qlt Qec Q5s QRq Q58 Q5e QaBh QaO QSs QFs Qyy QR4 QRt QSd QvH QSe Qys QLq Qgf Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QeT QWm QWb QoX QfB QpK QW9 QV3 QW0 Ql2 QabT QfK QXI Q3h QUT QabZ Qabd Qaba Qib Qdo QbEV QbEW QdL QI8 QIu Qbc Qacq QadB QadC QadD QUx QaAD Q6j Qaqx QtM Qqx Qj8 QgA QXx QbBw QbBb Q7F Qrs QaMi.

Import QbDa QbCU Q4m QgF QkM QbCO Qd3 QUy QDS QwH Qmz QaR QbP QIi QuC Qxa Qjp QdE QhQ QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qo2 Qb4A QPb QPM QoN QN2 QGK Qkm QVx QiD Q1X Qb7X QbEu QQT.

Import QjH Qmp QMH QPY Q1W QvI QacJ QaZX Q8M Qde Qcn QaEy Qfc Qiw QLE QTJ Qjt QjU QaqR Qd9 QU6 QVF QkS.

Import Qiy Ql9 Qce Qb7 QdO Qro QKL QL9 Qk1 QN6 Qqm Qcz Quj Qda QcO Qg7 QgN QgH Qd4 QPK QnO Qgy QaU Qt7 QI2 QlL QwJ QdP Qbq Q1l Qjy QmD QNg QbEw QbBO QfN QsJ QbDT QRN QiP QwM Qdk Qnc QdK QaqS Qj4 QdG QU8 QwG Qet Qb3 Qcy Qh9 QkA QFh QWI QeN Qzg Q2G QIl QPZ QaV Qgo QfD Qg5 QgX Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QbE QfC Qam Qa1 Qag QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QbN Qab QcT Qey Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qca QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ Qb2 Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG QcW QSJ Q7m Q5P Qf8 QYN QiW Q7J Q8k QwC QYU Q6i Q7K Qun Qbj Q1c QXy QwP QWF QUm Q8I Q7L Q8N Q8Y Q9c QpC Qgl QhR Qc0 Qba QwW QBz Qmd QiG Qa0 Qog QqM Ql5 Qkl QnE Qq7 QcD QBN Qk4 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq Qa3 QoQ Qkg Qbh QCD QDB QiU QDw Qfi QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk QBp QkG QGT QjE.

Import QYd Qadq QBJ QajI QajN QajR Q8Z.


Import Q8D QajE.

Import Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU QEN QadY Qbg Qadl.

Import QEs QFc Qhz Q2H Qbf Q5l Qadp QXn QLf Q8j QajX Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA QaL Qb4 QaJ QaX Qrb Qa4 Qbe QbF2 Qk3 QbGi QbEP QbGj Qaf Qaa QbGk QbGn QQH QAh Qf5 QbGo QbGp QbGg QoU QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qjv QkN QbH3 QbH4.

Import QbH5 QbH6 Qps Qcm Qjo QbHI.

Import QbEt QbEv QU QaZ Qaw Qig Qay QbD QdU Qdt QcK Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll QFo QvU.


Import Qdy Qr4 QjW QV7 QeZ Qbd QY QjI QM8 Qg6 Qbb Qac Qb9 QbQ QaI Qad Qbt QaW Qcp QbEX QPD Qxe QbJ Qfd Qad5 Qgw Qsg QD8.

Import Qaj QG Qiu QVw Qdh QbEr Qbn Qa6 Qan Qai QbH Qav QakH Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi QN Qk5 QJ Qa7 Qbi.

Import QD5 QQ1 QT3 QJd QXU QbEU QCd Qjl QbEs Q0R Qke QbT QbB QDx Qpm QRR QGt Q2u Q2I Qae QVk Qid Q8H Qi2 QIK QIf QdH Qb9a QO5 Qqj QakQ QoR Qwb Qpd Qfb QzR Qnw QR1 QDq QRZ QS6 QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF QaB QgB QaH Qak QadZ QDr Qadj Qadk Qada Q9G QbM Qd8 QOs QO4 Qgr Qaz QgL QG8 QVB Qr2 QeI QajT QajU QgD QmG QSK QWc QbHJ QkE QqH QGL QSW Qfv QWE QdX Qn5 QQZ Qqn Qmc QhE Qb8 Qbo QcH Qe8 Qkw Qwe Qnk Qii QjR QhY Qyx Qyr Qcg.


Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition Yj1:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "c")].
Definition Yxz:prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local(strlit "c")].
Definition YCl:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_balance)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_balance_shape:Yh guestFn_op_balance=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq Yj1(panLang.Seq Yxz(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]YCl))))).
Proof. reflexivity. Qed.



 
Lemma Yh0 {F} root(start s t:state 64 F)key sh f es q r:
reached root start(DecCall key sh f es q)s ->evaluate(DecCall key sh f es q,s)=(r,t) ->Yaf r ->
exists b ls rt r0 z,QJ.entry_call s f es b ls rt/\reached root start b(set_locals ls(dec_clock s)) /\
evaluate(b,set_locals ls(dec_clock s))=(r0,z) /\Yaf r0/\
((exists val,r0=Some(panSem.Return val) /\reached root start q(set_var key val(set_locals(locals s)z)) /\
exists last,evaluate(q,set_var key val(set_locals(locals s)z))=(r,last) /\Yl t=Yl last) \/
(exists tag ex,r0=Some(Exception tag ex) /\r=r0/\Yl t=Yl z)).
Proof.
intros Site E Fl;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s f es b ls rt)by(exists vs;auto).
assert(In:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact Site|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]).
destruct(evaluate(b,_))as[[res|]z]eqn:Call;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
exists b,ls,rt,(Some(panSem.Return v)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Logic.I|left]]]].
exists v;split;[reflexivity|split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|]].
destruct(evaluate(q,_))as[r1 last]eqn:Tail;injection E as<- <-;exists last;split;reflexivity.
- injection E as<- <-.
exists b,ls,rt,(Some(Exception tag ex)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Fl|right]]]].
exists tag,ex;split;[reflexivity|split;reflexivity].
Qed.

Lemma YkM {F} root(start s t:state 64 F)p q r:
reached root start(Seq p q)s ->evaluate(Seq p q,s)=(r,t) ->
(exists o,evaluate(p,s)=(Some o,t) /\r=Some o) \/(exists u,evaluate(p,s)=(None,u) /\reached root start q u/\evaluate(q,u)=(r,t)).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:P in E.
- left;injection E as<- <-;exists o;split;[exact P|reflexivity].
- right;exists u;split;[exact P|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ P)]|exact E]].
Qed.

Lemma standalone_no_return {F}(s t:state 64 F)f es v:evaluate(panLang.Call(Some(None,None))f es,s)=(Some(panSem.Return v),t) ->False.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;
repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E.
Qed.

 
Definition Ycc {F}(o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=
nested_frames root stack((ev,rec)::tail) /\rj_inv o ev rec tail l bs tx msg fence first x/\
YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yet x bs pl rows n bo arr tx log builder msg fence first.

Lemma Yffv {F}(s z:state 64 F)k v:Ya(set_var k(ValWord v)(set_locals(locals s)z))k v.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k))as[_|Ne];[reflexivity|congruence]. Qed.
Lemma Yffw {F}(s z:state 64 F)k k' v w:k<>k' ->Ya s k' w ->Ya(set_var k v(set_locals(locals s)z))k' w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k'))as[E|_];[congruence|tauto]. Qed.

Lemma Yffx {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
rj_inv o ev rec tail l bs tx msg fence first t \/
exists u last,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfIp body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(Yj7 body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;exact(Yji z t o root stack ev rec tail l bs tx msg fence first N Ft Iz)].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|exact(conj Tail Ft)]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma Yffy {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Ym7 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdFc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yji s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfYU(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact(Yffv s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma Y4z {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N&Ix&LF&LH);split;[exact N|split;[exact(YTE o x y root stack ev rec tail l bs tx msg fence first N E D B Ix)|split]].
- exact(YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma Yf6 {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
Yl y=Yl x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply Y4z;[unfold Yy;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.

Lemma Yffz {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
rj_inv o ev rec tail l bs tx msg fence first t \/
exists u last w,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y4z o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;exact(proj1(proj2(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeb _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:YxA s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Yf6 o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[reflexivity|exact(conj Tail Ft)]]]].
Qed.

 
Lemma Yfg0 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(Yxz,s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\
YbW t bs tx/\locals t=locals s.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yffu en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr
(Yji s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(YdM s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact(Yji z t o root stack ev rec tail l bs tx msg fence first N Ft I1)|split;[exact(Ycl z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(YdM z t _ _ Ft I3)|exact Loc]]].
Qed.

Lemma YT8 {F}(s t:state 64 F)o:mapped s ->evaluate(Yxz,s)=(Some o,t) ->Yaf(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free YeH Yxz=true)by(vm_compute;reflexivity).
exact(Yjw(Yxz,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.

 
Theorem Yfg1 input ctxt s0 k fb T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq Yj1(panLang.Seq Yxz(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
reached QG.entry_call start fb h ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yffx _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1&l1&S1&M1&B1&R1&F1)];[exact Done|apply(Yji l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(Yffy _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Yji l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(Yffz _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3&l3&c&S3&M3&B3&Loc3&R3&F3)];[exact Done|apply(Yji l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yef(effect_function YcH 2)Yj1=true/\
keeps_local(strlit "addr")Yj1=true/\keeps_local(strlit "c")Yj1=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Ytc u3 l3 h root stack ev rec tail l bs tx msg fence first Yj1 2 _ Cc M3 N I3 E Lf). }
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Yj1 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
destruct(Yfg0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yji last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd5 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Ytc u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(Yji z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

Definition hash_tail:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_extcodehash)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_extcodehash_shape:Yh guestFn_op_extcodehash=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq Yj1(panLang.Seq Yxz(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]hash_tail))))).
Proof. reflexivity. Qed.
Example account_tails_checked:Yef(effect_function YcH 3)YCl=true/\Yef(effect_function YcH 3)hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem Yfg2 input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_extcodehash)h ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_op_extcodehash,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start.
exact(Yfg1 input ctxt s0 k _ hash_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodehash_shape(proj2 account_tails_checked)).
Qed.

 
Theorem Yfg3 input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_balance)h ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_op_balance,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite op_balance_shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yffx _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1&l1&S1&M1&B1&R1&F1)];[exact Done|apply(Yji l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(Yffy _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Yji l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(Yffz _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3&l3&c&S3&M3&B3&Loc3&R3&F3)];[exact Done|apply(Yji l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yef(effect_function YcH 2)Yj1=true/\Yef(effect_function YcH 3)YCl=true/\
keeps_local(strlit "addr")Yj1=true/\keeps_local(strlit "c")Yj1=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ct&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Ytc u3 l3 h root stack ev rec tail l bs tx msg fence first Yj1 2 _ Cc M3 N I3 E Lf). }
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Yj1 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
destruct(Yfg0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yji last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd5 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Ytc u6 last h root stack ev rec tail l bs tx msg fence first YCl 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(Yji z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

 



 



 



 
End QjA.

Module QMM.
Import Qag QaF QaU Qbm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaJ Qap QQ Qcg QJ.
Open Scope N_scope.
Import Qat QaE QeZ QaJ.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qb4I Qi5 Qb43 QQZ QVC.
Import panLang.
Import Qam Qgy Qd3 QeV QjR QhY QD8 Qkw.
Import ListNotations.

Definition YLE(ev a:word 64):=
a<>(ev+n2w 16)%w/\w2n a+8<=w2n ev+240.

Lemma Y1q {F}(s:state 64 F)ev f args cost p ls rt r z:
YrE f=Some cost ->mapped s ->YH ev ->YF s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
globals z=globals s/\forall a,YLE ev a ->memory z a=memory s a.
Proof.
intros Price M Fr Ev Entry Run Flow;pose proof Entry as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock s))in*.
unfold YrE in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)QD8.YE2 Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
+destruct(YCi en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en z ev sp rv Ev Read Run)as(G&_&W).
split;[exact G|intros a(Ne&_);exact(W a Ne)].
+pose proof(YOG en z tag ex(proj1 M)Run)as Eq.
split;[exact(f_equal snd Eq)|intros a _;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst;exfalso;rewrite(proj1 M)in Look.
exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look en z ex(proj1 M)Run). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(YwW en z ev v(proj1 M)Ev ltac:(lia)Run)as(G&W).
split;[exact G|intros a(_&Lo);apply W;now left].
Qed.

Import Qcu Qb3u Qb3t QwH QDx Qb3 Qj8 QbM Qac.
Lemma Yfg4 {F}(s z:state 64 F)(op:word 8)r:
Yuc s op ->mapped s ->
evaluate(dispatcher,Ya0 s(w2w op))=(r,z) ->Yaf r ->
Yl z=Yl s.
Proof.
intros[(Pop&Zero)|(Byte&owner&message&flag&Static)]M Run Good.
- exact(YesO(Ya0 s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YesG(w2n op)(Ya0 s(w2w op))z owner message flag r Byte eq_refl(proj1 M)Static Run Good)).
Qed.

Lemma Yfg5 {F}(s t:state 64 F)ev rec(op:word 8):
Yuc s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros Early Fetch M Fr Gap L Call;apply(Y5a s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;pose proof(Yfg4 s z op r Early M Run Good)as Eq.
split;[exact(Yer s z ev rec(f_equal(@Yy F)Eq)L)|].
intros a _;now rewrite(f_equal(@memory 64 F)Eq:memory z=memory s).
Qed.

Lemma Yfg6 {F}(s t:state 64 F)ev rec(op:word 8):
Yuc s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->Yad s ev ->
evaluate(YA,s)=(None,t) ->Yad t ev.
Proof.
intros Early Fetch M Fr Gap L Buf Call.
refine(proj2(YdeJ s t ev rec _ Fetch M Fr Gap(conj(proj1 L)Buf)_ Call)).
intros z r Run Good;exact(YM9 s z ev rec(Yfg4 s z op r Early M Run Good)(conj(proj1 L)Buf)).
Qed.

Theorem Yfg7 {F}(s t:state 64 F)ev rec(op:word 8):
(Yuc s op \/YtV s op) ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->Ya3 s ev rec ->evaluate(YA,s)=(None,t) ->
(forall key,List.In key Qb4I.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,YLE ev a ->YeC ev rec a ->memory t a=memory s a.
Proof.
intros Case Fetch M Fr Gap St Call.
set(en:=Ya0 s(w2w op))in*.
set(Q:=fun x:state 64 F=>YPQ s x ev rec/\globals x=globals s/\
forall a,YLE ev a ->memory x a=memory s a).
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
destruct Case as[Early|(e&Active&Short)].
{ pose proof(Yfg4 s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal(@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal(@memory 64 F)Eq).
split;[apply(Ye3W s s z ev rec(f_equal(@Yy F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold YF in Active;rewrite(proj1 St)in Active;injection Active as<-.
refine(Yesi ev rec Q(fun x H=>proj1(proj1 H))_ _ en z(w2w op)r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl)))Run Good).
- intros x y E(C&G&W);split;[exact(Ye3W s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y(C&G&W)Entry Body End;split.
+exact(Yesj s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+destruct(Y1q x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K&Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(_&G&Keep).
split;[intros key _;change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G|intros a A _;exact(Keep a A)].
- destruct(Act z _ Run eq_refl)as(((Ev&Cur&Empty&_) &_) &G&Keep).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnI entry u ev rec err v Qb4I.rollback_counter_keys ltac:(vm_compute;reflexivity)
Mz Empty Ev Cur Fr Gap Arg Body)as(K&Keep2).
split.
+intros key I;rewrite(f_equal(@globals 64 _)End:globals t=globals u),(K key I).
change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G.
+intros a A Hand;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact(Keep a A).
Qed.
End QMM.

Module QDI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QiV Qeo Qe2 Qa3 QQy Qxs QrP Qap QaC Qbq QQ Qbm QeF Qcg Qaf QJ Qac Qag Qb4z QN QEo Qad Qbp.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.

Lemma Yfg8 {F} stmt(s t:state 64 F)fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaW r ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Static M Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H. }
refine(Yup stmt s P Transport _(YoW stmt s P Transport YcH _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
- intros site f args Checked Here x p ls rt o z At P0(vs&_&L&_)Call End;pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f(YA3 f Checked))as K.
exact(eq_trans(Ybx key 7 f K vs p ls rt L(set_locals ls(dec_clock x))z o C Call)P0).
Qed.

Lemma Yww {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->table_heap_frame x y hp stop ->
(forall key,List.In key rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior& (rn&State) &Fl)Frame Keys Before After.
assert(R0:Yrl x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior)
by(exists rn,L;exact State).
destruct(YetK x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R0 Frame
(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl))) (Keys _(or_intror(or_intror(or_introl eq_refl))))Before After)
as(ry&Ly&N&Cap&Dir&Hist&Ry&Oy&_).
destruct State as(_&_&_&_&R&_&E&Cv).
destruct Frame as[H Pt Al Span Bs Ts Dom Byt Keep].
destruct(Yea3 x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(_&Ey).
exists prior;split;[exists ry;exact(conj N(conj Cap(conj Dir(conj Hist(conj Ry(conj Oy(conj Ey Cv)))))))|exact Fl].
Qed.

Lemma YcN {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yl y=Yl x ->
Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybw y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After Fr Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
assert(G:globals y=globals x)by exact(f_equal(@globals 64 _)Fr).
refine(Yww x y hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact(f_equal(@memaddrs 64 _)Fr)|exact(f_equal(@be 64 _)Fr)|].
intros a End;exact(f_equal(fun z=>memory z a)Fr).
- intros;now rewrite G.
Qed.

Lemma Yfg9 {F} stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
Ya3 s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Static M Fr St Run Flow Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(Ys5 stmt s t ev rec fuel r Static M Fr St Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yww s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _
(Yfg8 stmt s t fuel r Static M Run Flow)Before After).
constructor;[exact H|unfold Yo;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End QDI.

Module QOu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QMM QDI QrP QZ Qap QaF QaC QaU QQ QQZ Qel QJ Qac QN Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Definition Yle {F}(s t:state 64 F):=
globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.

Lemma YfgA {F}(s t u:state 64 F):
Yl u=Yl t ->Yle s t ->Yle s u.
Proof.
intros Eq(G&D&B&W).
split;[exact(eq_trans(f_equal(@globals 64 _)Eq)G)|].
split;[exact(eq_trans(f_equal(@memaddrs 64 _)Eq)D)|].
split;[exact(eq_trans(f_equal(@be 64 _)Eq)B)|].
intros a I;exact(eq_trans(f_equal(fun x=>memory x a)Eq)(W a I)).
Qed.

Lemma YW0 {F}(s:state 64 F)ev f args cost p ls rt r z:
YrE f=Some cost ->mapped s ->YH ev ->YF s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
Yle s z.
Proof.
intros Price M Fr Ev Entry Run Flow.
destruct(Y1q s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)as(G&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj G(conj D(conj B _))).
destruct Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
intros a Hi;apply W;split;[|lia].
intro E;subst a;rewrite Yq in Hi by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YfgB {F}(s:state 64 F)f args p ls rt r z:
arithmetic_reader 5 f=true ->mapped s ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
Yle s z.
Proof.
intros Ar M Entry Run.
destruct(YBi s z _ _ p ls rt _ Ar(proj1 M)Entry Run)as(Mz&Gz).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj Gz(conj D(conj B _)));intros a _;now rewrite Mz.
Qed.

Lemma YyO {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yle s t ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After(G&D&B&W)Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yww s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
- intros;now rewrite G.
Qed.
End QOu.

Module Q1K.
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
Import QMM QY QZ Qap Qbm QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.


Definition meter_cells {F}(s t:state 64 F)ev:=
forall i,i=32 \/i=64 \/i=192 ->Yj t ev i=Yj s ev i.

Lemma YfgC {F}(s t:state 64 F)ev:
YH ev ->(forall a,YLE ev a ->memory t a=memory s a) ->meter_cells s t ev.
Proof.
intros Fr W i I;apply W.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.
End Q1K.

Module QXV.
Import QOu.
Import asm.
Import QaB Qae Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ Qaa QG.
Import SourceSemantics.
Import QbEq QbEs Qjl QkE QbP QqH Qke QaU Qap QdX Qn5 QdH Qfv QgL Qa8 Qan QaV Qaj Qab QY QaF Qyr.
Local Opaque evaluate guestAst Yi.

Import QjA Qiq QfM Qax Qcz Qav Q9G QbEx QajU Qpa QmG Qbo Qac Qad.
Import extra.
Import QSW QQZ Qii Qeo Q0Z Qyx Qqn QJs Qam QjR QD8 Qbg Qfv.

Import QbM QbF3 Qd8 Qel Qkw QWE QhY Q1K QMM.
Lemma YfgD {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells s t ev/\Yle s t) /\(Yad s ev ->Yad t ev) \/
exists u last v,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
(meter_cells s u ev/\Yle s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,v) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfIp body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(Yj7 body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(YW0 s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(YfgC s z ev Fr);exact(proj2(Y1q s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left].
2:{
destruct Entry as(vs&A&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)YE2 Look)as Eb;subst bd.
pose proof(YOG(set_locals ls(dec_clock s))z tag ex(proj1 Ms)Body)as Mem.
split;[|split;[split;[intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfgA s z t Ft Heap)]|]].
2:{ exact(Yen s t ev(eq_trans(f_equal(@Yy _)Ft)Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
apply(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(Y4z o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj(YfbN s u key _[]ev 1 Price Ms Fr(proj1(proj1 LF))Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YfgE {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells s t ev/\Yle s t) /\(Yad s ev ->Yad t ev) \/
exists u last w,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
(meter_cells s u ev/\Yle s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y4z o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YfgB s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfgA s z t Ft Heap)]|]]].
2:{ destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yen s t ev);rewrite(f_equal(@Yy _)Ft:Yy t=Yy z).
unfold Yy;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeb _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yen s z ev);unfold Yy;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YxA s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Yf6 o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YfgF {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yaf r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells s t ev/\Yle s t) /\(Yad s ev ->Yad t ev) \/
exists u last w,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
(meter_cells s u ev/\Yle s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(Y4z o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YfgB s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start(fun u=>meter_cells s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;unfold Yj;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yf6 o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfgA s z t Ft Heap)]|]]].
2:{ destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yen s t ev);rewrite(f_equal(@Yy _)Ft:Yy t=Yy z).
unfold Yy;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in*.
destruct(YBi s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yen s z ev);unfold Yy;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YxA s u key f es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(Yf6 o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma YfgG {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u/\mapped u/\Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\
(meter_cells s u ev/\Yle s u) /\(Yad s ev ->Yad u ev) /\Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(YW0 s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(YfgC s z ev Fr);exact(proj2(Y1q s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Ym7 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdFc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yji s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfYU(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(YfbN s u key _ es ev 0 Price Ms Fr(proj1(proj1 LF))Bind)|];split;[exact(Yffv s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End QXV.

Module QbHK.
Import asm.
Import QaB Qae Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ Qaa QG.
Import SourceSemantics.
Import QbEq QbEs Qjl QkE QbP QqH Qke QaU Qap QdX Qn5 QdH Qfv QgL Qa8 Qan QaV Qaj Qab QY QaF Qyr.
Local Opaque evaluate guestAst Yi.

Import QjA Qiq QfM Qax Qcz Qav Q9G QbEx QajU Qpa QmG Qbo Qac Qad.
Import extra.
Definition YfgH(p:prog 64):bool:=
match p with panLang.Call _ f _=>bool_decide(f=strlit "warm_after_charge")|_=>false end.

Definition YDU(ck:mlstring):prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local ck].

Lemma YKn {F}(s u:state 64 F)lower ck:
mapped s ->base_addr s=n2w sourceBase ->
YD QG.entry_call s lower ->
YC QG.entry_call s lower ->
reached QG.entry_call s(YDU ck)u ->lower<=clock u ->Y8 u.
Proof.
intros M Base U P Site Time.
refine(YkR YfgH s u(YDU ck)lower _ _ eq_refl eq_refl _ _ _ M Base U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.

Import QbM QajH Qd8 QajG.
Lemma YfgI {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first addr c ret:
YH ev ->mapped s ->
YfR s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->
Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
YfR t ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
(forall w,w2n Yz<=w2n w ->memory t w=memory s w) /\(Yad s ev ->Yad t ev) /\Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Setup Ix Hi Fit Addr Cw Run.
set(P:=fun x:state 64 F=>YfR x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
(forall w,w2n Yz<=w2n w ->memory x w=memory s w) /\(Yad s ev ->Yad x ev) /\Yet x bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall x y,Yl y=Yl x ->P x ->P y).
{ intros x y Eq(A&High&Buf&B).
pose proof(f_equal(@Yy _)Eq)as G;pose proof(f_equal(@memaddrs 64 _)Eq)as D;pose proof(f_equal(@be 64 _)Eq)as E.
exact(conj(YnL x y ev rec ev bs pl rows n bo arr tx log builder msg fence first G D E A)
(conj(fun w L=>eq_trans(f_equal(fun z=>memory z w)Eq)(High w L))(conj(fun b=>Yen x y ev G(Buf b))(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first B G D E)))). }
change(evaluate(panLang.Seq(panLang.If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(panLang.If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Move u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Move s en eq_refl(conj Setup(conj(fun _ _=>eq_refl)(conj(fun b=>b)Ix))))as(Live&_&Buf&Ready&Order).
assert(S:YdGI en ev).
{ right;right;exists addr;split;[reflexivity|].
destruct Ready as((hp&_&_&_&Hp&_) &_);exists hp;split;[exact Hp|right;auto]. }
apply(Move fin u Inner).
split;[exact(YdGJ en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(YdeC en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(fun b=>YdeD en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall(Buf b))|].
split;[exact(proj1(Ydek en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Ready(or_introl(conj Hi Fit))eq_refl S WCall))|].
exact(YfbF en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Order eq_refl S WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Setup(conj(fun _ _=>eq_refl)(conj(fun b=>b)Ix))).
Qed.

Import Qbj QeI Qmc Qgr Qcp QcA QbHJ Qas.
Lemma YM5 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:
Y8 s ->mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->
locals t=locals s/\Y8 t/\(forall i,i<280 ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev) /\exists aa ak,Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
assert(Setup:YfR s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(YeV s ev rec(proj1(proj1 Ix)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(Yffu en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr
(Yji s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(YdM s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact Loc|].
pose proof(Yji z t o root stack ev rec tail l bs tx msg fence first N Ft I1)as Jt.
pose proof(YnL s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(YfgI en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se
(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz&High&Buf&Hz).
split;[exact(proj1(YnL z t ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;lia. }
split;[intros b0;exact(Yen z t ev(f_equal(@Yy _)Ft)(Buf b0))|].
destruct Sz as(_&_&St&_&aa&ak&Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(Yil z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz
(f_equal(@Yy _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End QbHK.

Module QbHL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj.

Import Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qar.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbd QcF Qbs Qbj QaI Qaq Qas QaQ Qad Qbt QaW Qae.
Import SourceSemantics Parameters.
Import Qcw Qcv Qah Qau Qan Qaj Qdy QaM Qais QfQ QQ QcB Qai Qaf Qao QJ Qcq QMI QaI QN QdF QG Qad Qgm Qkc Qf7 Qae Qgg Qaq.
Import SourceSemantics.
Import QQl Qcw Qj0 QcB Qdv Qjb Qnd Qh8 QVR QcF Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq QaI Qfi QlS Qbp.
Import Ast HostMemory.
Import Qb1z QaB QT QU Qau Qan Qaj Qu4 QQ Qab QbL Qgr Qac Qag QJ Qfd QgB Qaa Qbj QaI QN QdF Qqd QG Qad Qbp Qae Qam.
Import asm.
Import Qat QaE QpC Qgl Qak Qa1 QhR Qc0 Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qaa Qav QcA QgM Qaj Qgp QiT QbF QnE QG QbI QCg Qqa QtD QEr QDF QCq.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qah ProtectedGlobal.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw QDq QRZ QS6 QeP QcN QbG QbZ QaF Qadb Qb9 QUT Qfi Qbb QpK Qadc QjI QHk QzW Qacx Qte Qacy QfB QuD.


Import Qbd QY QZ QaH Qaw Qas Qad QaW Qcp QSK QaB QT QU QQ QnT Qab QJ Qac QN QaQ Qae Qno Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import Qaam Qacu Qbz Qail Qoh Qaid Qaih QPZ QaA Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK Qg6 QUm QsN QWF Qgr Qbj Qbp QPD Q47 QR1.
Import extra.
Import Qag QcD QaP QaO QbJ QaG QZ QgT Qfl QdT Qdd QaK Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QiO QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qak Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qa9 Qan Qab Qdi Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj Qbp QUm QWF.

Import QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw QZA QN QT Qae Qad Qbf QBb QsS Qfo Qam Qxo QzF Qc5 QbL QaB QaS Qah QHj Q2Q Q1w Qfg Qdo Qvp Qaf QG Qau QQ QacR Qbw QJ QaN QaD Qaw Qac QU Qb9L Qb9K QOh QgB Qqd QOd QbT.
Import option.

Import Qa3 ProtectedGlobal Qdk QaL Qag QaE.
Import Qyp Qaj8 QJ8 Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3 QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qa1 Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl QjX QmN QG Qaj Qau.


Import QfQ QfM Qsh Qbv.
Import QbX Qaf Qbu ProtectedGlobal.
Import Qah Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN Qam Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QdU Qdt Qaw QfG QgM QaP Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qad QaCn Qae QeX Qlw Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import Qb9s Qb9v Q68 Q1A QbA6 Qib.



Import Qi3 Qjq QaL QkF QcW.


Import Qhz Qa8 QhL QeY Qlu QkW QiV.

Import QdH QQC QSo.

Import QUU QU7 QVb Qi8.

Import Qkf Qeo QxW QV9 QVu QIu QpC QPs QI8.

Import Qmw Qae6 QSp QSy Qkr Qad4 QGi QkD QpU.




Import Qbp.




Import QJa QJe QII QK3 QqB QKy QlJ.



Import QXS Q0Q Q1a Qaqc Qaqd QVx Qbd QaW QaA Qbb QaI Qd5 Qbj QR3.

Import QbCw Qiw QbD7 QbCy QCd QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 QlH QUX QbDA Qu1 QbDF QbDJ QbDL Q0y Qx7.

Import QbDK QFZ Qa62 QbDI QqM Q0Z.


Import Qon QhY Qkd Qx6 QhP Qh2 QDW QbDM.

Import Qn5 Qlc QbDN Qjs QbDO Qpm QDx QbA9 Q5f QdL.

Import QGQ Qnr Qzm Qrb QwR QwY QnO QbZ QHS QNm QA5 QJp QkA QcO Qa4 QHT QO6 QN4 Qym QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qd3.


Import QjZ Qkm Qaq QbB Qai.

Import QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QbDT Qxm QjU Q48 Qjt QbDV Qj4 QqG QBp Qkl Qk4.


Import QbEQ QbEP QAM QdQ Qat QaE Qcm Q3k Qc4 Qpd Qb8 QIg QUL QYE QJN QAt QxX QSN.

Import QnH QbDa Q4m QaR QmS Q5m QTS QbDb QSk Qaz QTL QCi Qcz Qnz QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 QMT QoU QO1 QadS QiP QsJ QDa QEk QGK Qad QbBO QoN QoA Qsk QU8.

Import QFh Qcy Qh9 QAC QN6 Qmi QW4 Qgy QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QdG QbAw QbAv.

Import QlL QMS QuA Qnc Qda QAf QoQ QiT Qgp Qkg Qqi QaO QBk Qj7.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import Qq7 Qa1 MessageFields.

Import QbT QaM Qy3 QfN QkN QbDX QRN.

Import QN2 QzA QWH Qyy QAw QVT QRq QdM QaH QaS Qae QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 Qk5 Qet.

Import Qzg QjE QaN Qog Qay Qe8 Qel QaKt Q2y Qa7b.


Import QRT QqE Qwe Qa9c QC2 QlW Qch QjP QxQ Qbr QbEO Q7S QQ1 QcK QaB Qbi Qbh.


Import Qvg QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu QbI QEW QOa Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 QNZ Qps Qjo QhB Qac.

Import QaU Qah Qrg QbX Qkn Qa9S QnV Qbm QaJ Qa9T.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y QiN QbU QpO Qjv QLD Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7 Qa3 QQu Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O QbES QT3 QJd QbET QVy QbEU QXU QbEV QbEW Qke Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QY Qe3 QdQ Qr6 Qb7 QaL Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ QnO QGe Qac QaB Qay Qam Qnr QaJ QeF Qab Qps QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QbBs QbC6.
Import Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU QdX QhP QqB QbM QdH QaF QQ Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7.
Import list.
Import QbCr QqB QbCs QbCt QbCu QTj Qgy Qd3 QUy Qb3 Qbw QAt Qcu QeN QaR Qet QbP Qfb QDa QiP QsJ QGK QwG QPM QoN QfN QN2 Qk2 QqA QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qe5.

Import QjK QpO.

Import QhR Qim Qav Qhq Qig QaP QfU.

Import QcZ QX0 Qk4 QQt QFo Qgp QaD Q1G Qnc QTJ.

Import Q3j QaS QT QN QU QY Q0P Qaw QTe QQk Q2W QaG QaK Qnu Qak QQ Qa6 Qap QZ.
Import QOF Q3G Q2a QbF QbK QbZ QYn QX3 Qda ProtectedGlobal Qa3 Qac.
Import QJA QKS Qyy QYO QAw.
Import ffi.
Import QBu Qwr QxS QGE Qvf Qep Qfa Qta QBW QBX QFt QGd QjQ Qye QiN QF9 QFR Qgn Qi8 QbY QGx QIs QzB QqN.



Import QqR QcP QDY QnV Q0s Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLI Qf0 Qb9y QYC Qy0 QbK Qgh QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe Qb9h QbA2.

Import Q2f QgO QiX.


Import Qn6 Qd5 QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS QoA.


Import Qmi Qsk QbAB Qf4 Qxi QkT Qu1 Qbp QbAO QbAN QbA6 QOK QwI QeX Qmk QgT Qgv Qn8 QiZ Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI Qoe.

Import Qxy QaCj Qlt Qec Q5s QRq Q58 Q5e QaBh QaO QSs QFs Qyy QR4 QRt QSd QvH QSe Qys QLq Qgf Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QeT QWm QWb QoX QfB QpK QW9 QV3 QW0 Ql2 QabT QfK QXI Q3h QUT QabZ Qabd Qaba Qib Qdo QbEV QbEW QdL QI8 QIu Qbc Qacq QadB QadC QadD QUx QaAD Q6j Qaqx QtM Qqx Qj8 QgA QXx QbBw QbBb Q7F Qrs QaMi Qkw.

Import QbDa QbCU Q4m QgF QkM QbCO Qd3 QUy QDS QwH Qmz QaR QbP QIi QuC Qxa Qjp QdE QhQ QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qo2 Qb4A QPb QPM QoN QN2 QGK Qkm QVx QiD Q1X Qb7X QbEu QQT.

Import QjH Qmp QMH QPY Q1W QvI QacJ QaZX Q8M Qde Qcn QaEy Qfc Qiw QLE QTJ Qjt QjU QaqR Qd9 QU6 QVF QkS.

Import Qiy Ql9 Qce Qb7 QdO Qro QKL QL9 Qk1 QN6 Qqm Qcz Quj Qda QcO Qg7 QgN QgH Qd4 QPK QnO Qgy QaU Qt7 QI2 QlL QwJ QdP Qbq Q1l Qjy QmD QNg QbEw QbBO QfN QsJ QbDT QRN QiP QwM Qdk Qnc QdK QaqS Qj4 QdG QU8 QwG Qet Qb3 Qcy Qh9 QkA QFh QWI QeN Qzg Q2G QIl QPZ QaV Qgo QfD Qg5 QgX Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qbk Qf2.
Import QbE QfC Qam Qa1 Qag QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QbN Qab QcT Qey Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qca QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ Qb2 Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qx1 QgG QcW QSJ Q7m Q5P Qf8 QYN QiW QhE Q7J Q8k QwC QYU Q6i Q7K Qun Q1c QXy QwP QWF QUm Q8I Q7L Q8N Q8Y Q9c QpC Qgl QhR Qc0 Qba QwW QBz Qmd QiG Qa0 Qog QqM Ql5 Qkl QnE Qq7 QcD QBN Qk4 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq Qa3 QoQ Qkg Qbh QCD QDB QiU QDw Qfi QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk QBp QkG QGT QjE.

Import QYd Qadq QBJ QajI QajN QajR Q8Z.


Import Q8D QajE.

Import Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU QEN QadY Qbg Qadl.

Import QEs QFc Qhz Q2H Qbf Q5l Qadp QXn QLf Q8j QajX Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA QaL Qb4 QaJ QaX Qrb Qa4 Qbe QbF2 Qk3 QbGi QbEP QbGj Qaf Qaa QbGk QbGn QQH QAh Qf5 QbGo QbGp QbGg QoU QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qb8 Qjv QkN QbH3 QbH4.

Import QbH5 QbH6 Qps Qcm Qjo QbHI.

Import QGL QbEt QbEv QU QaZ Qaw Qig Qay QbD QdU Qdt QcK Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll QFo QvU.


Import Qdy Qr4 QjW QV7 QeZ Qbd QY QjI QM8 Qg6 Qbb Qac Qb9 QbQ Qad Qbt QaW Qcp QbEX QPD Qxe QbJ Qfd Qad5 Qcg Qgw Qsg QD8.

Import Qaj QG Qiu QVw Qdh Qnk Qwe QbEr Qbn Qa6 Qan Qai QbH Qav QakH Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi QN Qk5 QJ Qa7 Qbi.

Import QD5 QQ1 QT3 QJd QXU QbEU QCd Qjl QbEs Qn5 Q0R QqH Qke QbT QbB QDx Qpm QRR QGt Q2u Q2I Qae QVk Qid Q8H QdX Qi2 QIK QIf QdH Qb9a QO5 Qqj Qfv QakQ QoR Qwb Qpd Qfb Qyr QzR Qnw QR1 QkE QDq QRZ QS6 QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbo QaB QgB Qii QaH Qak QadZ QDr Qadj Qadk Qada Q9G QbM Qd8 QOs QO4 Qaz QgL QG8 QVB QeI QajT QajU QgD QmG QSK QWc Qbj Q7w Qgr QaiZ QaI Qr2 Qaia.

Open Scope N_scope.
Import QbHJ Q7w.
Local Opaque Yi guestAst evaluate.

 
Lemma YfgJ {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop):
let buf:=YE bs in
Y7 s bs tx msg fence first owns ->owns buf 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
Y7 t bs tx msg fence first owns.
Proof.
intros buf(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Key Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yo;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YkD s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.

 
Theorem YfgK {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first:
let buf:=YE bs in
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
rj_inv o ev rec tail l bs tx msg fence first t/\Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf N(Lx& (owns&Rt&Res) &Ox)RM Lo End Gl D B W.
split;[|exact(Ydbi s t bs pl rows n bo arr tx log builder msg fence first RM Lo End Gl D B W)].
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&Fence&MsgFit&First&_).
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yqu s bs tx msg fence first owns _ Rt RM).
assert(Key:O buf 64)by(right;left;apply active_key_region).
pose proof(YfgJ s t bs tx msg fence first O RO Key Lo End Gl D B W)as ROt.
assert(Above:forall a,w2n msg+176<=w2n a ->memory t a=memory s a)by(intros a A;apply W;right;lia).
pose proof Lx as(Sx&Px&_).
destruct(YeV s ev rec Sx)as(sp&Sp&SpLo&SpRec).
assert(HpLim:w2n hp<=scratchStart)by(change scratchStart with(w2n Yz);exact Lim).
assert(High:forall a,w2n sp<=w2n a ->memory t a=memory s a)by(intros a A;apply Above;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YB b len a ->memory t a=memory s a)
by(intros b len a _ Mb(Cw&_);apply Above;lia).
pose proof Px as(Act&Tl&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r0/\YBF s p r0).
{ intros p r0[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(YeK s ev rec Act))).
- destruct(Ylv _ _ _ _ _ N p r0 I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(YeK s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yj s p 136=panSem.Word tab ->
w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite Tb in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&O5);lia. }
destruct(YQL s ev rec tail Px)as(hp0&Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(YfZx s t root stack ev rec tail l sp N D Gk);[|exact SpRec|exact High| | |exact Lx].
+intros low(h1&H1&L1);exists h1;split;[unfold Yo in*;now rewrite Gl|lia].
+intros a A;destruct(YyB s ev rec hp0 a(YeK s ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
*destruct(YJo s ev rec hp0 a(YeK s ev rec Act)Fe Hp0 A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists O;split;[exact ROt|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory t(p+n2w 136)%w=memory s(p+n2w 136)%w).
{ apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yj s p 136=panSem.Word tab)by(unfold Yj in*;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YBJ s t p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob&Mb);exact(conj(or_introl Ob)Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yq by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


Import Q25 Qaia.
Local Opaque Yi guestAst evaluate.

 
Theorem YfgL {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first row name key item hp:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
Yan s tx(record_offset row)(Yx item) ->Yo s hp ->YaP s hp item ->
YJF(Yx item)(array_order(table_arrays_at item))(YcZ(table_arrays_at item))key hp(Yau item) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
pose proof(Yffs en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret
N(Yji s en o root stack ev rec tail l bs tx msg fence first N Entry Ix)(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)
Me Member Field(Yh3 s en hp item Entry Row)Pe Al Limit Rel T Key V Body)as Ifin.
exact(Yji fin t o root stack ev rec tail l bs tx msg fence first N Exit Ifin).
Qed.

 
Theorem YfgM {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first buf:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
mapped s ->Ya s(strlit "k")buf ->evaluate(YdX 40 "k",s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N Ix Tables(hp&item&Ptr&Slot&Row&Size&Older)M Key Run.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
exact(YfgL s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8)"k" buf item hp
N Ix Tables Member Slot Ptr Row ltac:(left;left;rewrite Size;lia)M Key Run).
Qed.

 
Theorem YfgN {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first ret:
let buf:=YE bs in
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros buf N Ix Tables Cache Lo Floor M Buf Run.
set(R:=fun u:state 64 F=>Yam u bs pl rows n bo arr tx log builder msg fence first).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YTE o s t root stack ev rec tail l bs tx msg fence first N Data D B Ix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Re:R en)by exact(YQ2 s en _ _ _ _ _ _ _ _ _ _ _ _ Tables Before De Be).
pose proof(YTE o s en root stack ev rec tail l bs tx msg fence first N Before De Be Ix)as Ie.
assert(Ce:YfO en tx buf)by(apply(Yw8 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
assert(Rentry:R entry)by(eapply(Ycl en entry);[reflexivity|exact Re]).
destruct(YfgK entry z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first N
(Yji en entry o root stack ev rec tail l bs tx msg fence first N eq_refl Ie)Rentry Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Iz&Rz).
assert(Centry:YfO entry tx buf)by(exact(Yw8 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbj entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Ru:R u)by(eapply(Ycl z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:YfO u tx buf)by(exact(Yw8 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YfgM u mid o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first buf N
(Yji z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Ru Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YTE o mid t root stack ev rec tail l bs tx msg fence first N All D B Imid).
Qed.
End QbHL.

Module QbHM.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq QcB Qcw Qj0 QgK QcW QMI Qaiv Qaiw QPZ QaA QFb Qsm QiL Qf7 Qgg QacH Qaq QMy Qaiu Qaix QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 QeI Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaj1 Q8I Q7L.
Import Base.
Import QQl Qcw QT Qah QaT Qa9 Qj0 Qbk QcB Qdv Qaf QJ Qjb QN QG Qnd Qh8 QVR.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qb1z Qau Qan Qaj Qu4 QbL Qfd Qaa QdF Qqd Qbp.

Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU QZ QY Qdp QfK Qgf Qg0 Qi9 QBI Qdz QdM Qgj Qc6 QaG Qqr QpF Qdj QfB Qbo QaB Qfl Qaw QvH Qlt Qno Qfj Qb2 Qah Qve Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj.

Import Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qar.
Import panSem.
Import Qbj Qas QaQ QaW Qcw Qcv Qah Qau Qan Qaj Qdy QaM Qais QfQ QQ QcB Qai Qaf Qao QJ Qcq QMI QN QdF QG Qad Qgm Qkc Qf7 Qae Qgg QcF Qbd Qbs QbQ Qaz QFL Qcl Qbt QCb QbG Qbb Qb1 QaA Qaq QaI Qfi QlS Qbp.
Import asm.
Import Qat QaE QpC Qgl Qak Qa1 QhR Qc0 Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qaa Qav QcA QgM Qaj Qgp QiT QbF QnE QG QbI QCg Qqa QtD QEr QDF QCq.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH Qb8 QiU QDw Qah ProtectedGlobal.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QeP QcN QbG QbZ QaF QcF Qadb Qb9 QUT Qfi Qbb Qa5 QpK Qadc QjI QHk QzW Qacx Qte Qacy Qnw QfB QfL QuD QwP.

Import Qbd QY QZ QaH Qaw Qaq Qas Qad QaW Qcp QSK Qeb QaB Qcw QT QU QOs QUm Qg6 QQ QnT QMe Qab Qgr QiL QJ Qac QN QaQ QWF Qae Qno QaA QgD Qbt Qsm Qaam Qacu Qbj QhE QaI Qun Qbz Qap QM8 Qail Qoh Qaid Qaih Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK Qg6 QUm QsN QWF Qgr Qbj Qbp QPD Q47 QR1.
Import extra.
Import Qag QcD QaP QaO QbJ QaG QZ QgT Qfl QdT Qdd QaK Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QiO QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qak Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qa9 Qan Qab Qdi Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QMy QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj Qbp Qgr Qg6 QUm QWF.

Import Qb9I Qb9E Qb9J Qnw QZA QN QT Qae Qad Qbf QBb QsS Qfo Qam Qxo QzF Qc5 QbL QaB QaS Qah QHj Q2Q Q1w Qfg Qdo Qvp Qaf QG Qau QQ QacR Qbw QJ QaN QaD Qaw Qac QU Qb9L Qb9K QOh QgB Qqd QOd QbT.
Import option.

Import Qa3 ProtectedGlobal Qdk QaL Qag QaE.
Import Qyp Qaj8 QJ8 Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3 QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qa1 Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl QjX QmN QG Qaj Qau.


Import QfQ QfM Qsh Qbv.
Import QbX Qaf Qbu ProtectedGlobal.
Import Qah Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN Qam Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QdU Qdt Qaw QfG QgM QaP Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qad QaCn Qae QeX Qlw Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import Qb9s Qb9v Q68 Q1A QbA6 Qib.



Import Qi3 Qjq QaL QkF QcW.


Import Qhz Qa8 QhL QeY Qlu QkW QiV.

Import QdH QQC QSo.

Import QUU QU7 QVb Qi8.

Import Qkf Qeo QxW QV9 QVu QIu QpC QPs QI8.

Import Qmw Qae6 QSp QSy Qkr Qad4 QGi QkD QpU.




Import Qbp.




Import QJa QJe QII QK3 QqB QKy QlJ.



Import QXS Q0Q Q1a Qaqc Qaqd QVx Qbd QaW QaA Qbb QaI Qd5 Qbj QR3.

Import QbCw Qiw QbD7 QbCy QCd QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 QlH QUX QbDA Qu1 QbDF QbDJ QbDL Q0y Qx7.

Import QbDK QFZ Qa62 QbDI QqM Q0Z.


Import Qon QhY Qkd Qx6 QhP Qh2 QDW QbDM.

Import Qn5 Qlc QbDN Qjs QbDO Qpm QDx QbA9 Q5f QdL.

Import QGQ Qnr Qzm Qrb QwR QwY QnO QbZ QHS QNm QA5 QJp QkA QcO Qa4 QHT QO6 QN4 Qym QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qd3.


Import QjZ Qkm Qaq QbB Qai.

Import QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QbDT Qxm QjU Q48 Qjt QbDV Qj4 QqG QBp Qkl Qk4.


Import QbEQ QbEP QAM QdQ Qat QaE Qcm Q3k Qc4 Qpd Qb8 QIg QUL QYE QJN QAt QxX QSN.

Import QnH QbDa Q4m QaR QmS Q5m QTS QbDb QSk Qaz QTL QCi Qcz Qnz QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 QMT QoU QO1 QadS QiP QsJ QDa QEk QGK Qad QbBO QoN QoA Qsk QU8.

Import QFh Qcy Qh9 QAC QN6 Qmi QW4 Qgy QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QdG QbAw QbAv.

Import QlL QMS QuA Qnc Qda QAf QoQ QiT Qgp Qkg Qqi QaO QBk Qj7.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import Qq7 Qa1 MessageFields.

Import QbT QaM Qy3 QfN QkN QbDX QRN.

Import QN2 QzA QWH Qyy QAw QVT QRq QdM QaH QaS Qae QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 Qk5 Qet.

Import Qzg QjE QaN Qog Qay Qe8 Qel QaKt Q2y Qa7b.


Import QRT QqE Qwe Qa9c QC2 QlW Qch QjP QxQ Qbr QbEO Q7S QQ1 QcK QaB Qbi Qbh.


Import Qvg QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu QbI QEW QOa Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 QNZ Qps Qjo QhB Qac.

Import QaU Qah Qrg QbX Qkn Qa9S QnV Qbm QaJ Qa9T.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y QiN QbU QpO Qjv QLD Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7 Qa3 QQu Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O QbES QT3 QJd QbET QVy QbEU QXU QbEV QbEW Qke Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QY Qe3 QdQ Qr6 Qb7 QaL Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ QnO QGe Qac QaB Qay Qam Qnr QaJ QeF Qab Qps QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QbBs QbC6.
Import Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU QdX QhP QqB QbM QdH QaF QQ Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7.
Import list.
Import QbCr QqB QbCs QbCt QbCu QTj Qgy Qd3 QUy Qb3 Qbw QAt Qcu QeN QaR Qet QbP Qfb QDa QiP QsJ QGK QwG QPM QoN QfN QN2 Qk2 QqA QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qe5.

Import QjK QpO.

Import QhR Qim Qav Qhq Qig QaP QfU.

Import QcZ QX0 Qk4 QQt QFo Qgp QaD Q1G Qnc QTJ.

Import Q3j QaS QT QN QU QY Q0P Qaw QTe QQk Q2W QaG QaK Qnu Qak QQ Qa6 Qap QZ.
Import QOF Q3G Q2a QbF QbK QbZ QYn QX3 Qda ProtectedGlobal Qa3 Qac.
Import QJA QKS Qyy QYO QAw.
Import ffi.
Import QBu QbU Qwr Qd9 Qsg QxS Qb4 QGE Qvf Qep Qfa Qta Qc0 Qba QBW QBX Qbe QFt QGd QjQ Qye QiN.
Import ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qi8 Qjv QbY QGx QIs QzB QaJ Qt7 QqN QaL Qb7 QdO Qbi Qaf QG Qaj Qam Qbu QbX Qbw Qao Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH QhR QbZ Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLE QTJ QLI Qf0 Qb9y QYC Qy0 QbK Qdo Qgh Qib QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe QGK Qb9h QbA2.

Import Q2f QbP Qbn Qcr QaC QgO Qab Qbs Qgr QiX Qbj QcF Qdc Qa5 Qfi Qn6 Qd5 QbA8 QRG QAw QWH QVx Qpt QaX QaS QsJ QEk QDa Qpd QmS QoA QiP QiU Qgp Qa3 Qbz QbF Qmi Qgu Qsk QU8 Qag QJ QbAB Qgy Qf4 Qxi Qd3 QdG QaU QbBO QlL Qah QkT Qce Qu1 Qbp QbAO QbAN QbI QbA6 QOK QaR Qat QaE QwI QeX QbS Qmk QgM QgT Qgv Qn8 Qbf Qa0 QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qsp Qxy QaCj Qlt QyE Qec Q5s QRq QcI Q58 Q5e QaBh QaO QSs QFs QPb Qkm QoN QeN Q1X QfN Qyy QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll QFo QvU QQ Qav Qae Qdy Qr4 QjW QV7 QeZ QaA Qbd QY QjI QM8 Qg6 QaH Qbb Qac Qb9 QbQ QaI Qaq Qas QaQ Qad Qbt QaW QeP Qcp QbEX QPD Qxe QbJ Qfd QeI QgL.

Open Scope N_scope.
Import Qaix Qaj1 Qaj4 QOd Qjl QbT.

Local Opaque Yi guestAst evaluate.

 
Theorem YfgO input ctxt s0 k en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->YbW en bs tx ->YfO en tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yam last bs pl rows n bo arr tx log builder msg fence first/\YfO last tx buf/\YbW last bs tx.
Proof.
intros D start At U P G Idx Cache Bbuf Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(indexed_witness_nibble_order input ctxt s0 k en D At)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y19 en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
split.
- apply(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold YwA;cbn[List.map List.In];tauto.
- split;[exact(YddQ en last hp next bs tx buf Cache Hp H(proj1 Span)ltac:(lia)Bbuf ltac:(lia)Dom Byte Old)|exact(YddS en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H(proj1 Span)Dom Byte Old)].
Qed.

 
Theorem YfgP input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R st ->YbW st bs tx ->YfO st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last/\YfO last tx buf/\YbW last bs tx.
Proof.
intros D start At0 U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(Yph _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycl;[exact Eq|exact Tables]|exact(conj(Yi3 st last _ _ Eq Cache)(YdM st last _ _ Eq Idx))].
- pose proof(Ycl st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Y7g en fin bs pl rows n bo arr tx log builder msg fence first target v Re(Ynh st en bs Entry(proj2 Idx))High Fit Me Key Mark)as(Rf&Bf).
pose proof(YddP en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y2f st en tx Entry(proj1 Idx))Me Mark)as Af.
pose proof(Ydbm en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(Yi3 st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(YfgO input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(Qaa.Yn _ _ _ _ _ _ At0 AtW)U P(Ycl fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdM fin before _ _ Next(conj Af Bf))(Yi3 fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycl;[exact Exit|exact Rw]|exact(conj(Yi3 done_ last _ _ Exit Cw)(YdM done_ last _ _ Exit Iw))].
Qed.

Import Qeb QMe.
 
Theorem YfgQ input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account_optional)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock result ->w2n YG<=w2n bs ->
let buf:=YE bs in
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx buf ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->
Yam result bs pl rows n bo arr tx log builder msg fence first/\YfO result tx buf/\YbW result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C(A&B)Order Addr High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(YaD(YdX 8 "addr")_ ex result rv eq_refl Run1)as(after&Mark&Tail).
assert(AtA:reached QG.entry_call start(YmO(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(Yh guestFn_get_account_optional)ex(YmO(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:Yl mark=Yl ex)by reflexivity.
assert(Ca:YfO after tx buf).
{ exact(Y2e mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.

assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Ydbn mark after bs pl rows n bo arr tx log builder msg fence first target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y2f ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y6q mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Ynh ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycl;[exact Hit|exact Ra]|exact(conj(Yi3 after result _ _ Hit Ca)(YdM after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycl after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydbn m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y2f after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y2e m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi3 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y6q m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Ynh after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
pose proof(Ya6 _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(YfgP input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(Qaa.Yn _ _ _ _ _ _ At Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read TimeIn)as(Rf&Cf&Ifin).
split;[eapply Ycl;[exact Final|exact Rf]|exact(conj(Yi3 last result _ _ Final Cf)(YdM last result _ _ Final Ifin))].
Qed.

Import Qbp Qbj Q1c Qaiw.
 
Theorem YfgR input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->w2n YG<=w2n bs ->
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->YbW s bs tx ->
Yaj bs tx ->Ya s(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\YfO t tx buf/\YbW t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr High Fit Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YfO u tx buf/\YbW u bs tx).
change(R t).
refine(YLL input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu);split;[exact(Ycl u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(Yi3 u v _ _ E Cu)|exact(YdM u v _ _ E Iu)]].
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yo in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YH0 u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(Ydbp u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+exact(YddS u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach _ AddrP(Re&Ce&Ie)OptRun.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
exact(YfgQ input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End QbHM.

Module QbHN.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QQl Qcw QT Qah QaT Qa9 Qj0 Qbk QcB Qdv Qaf QJ Qjb QN QG Qnd Qh8 QVR.
Import Base Classical.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb.


Import QAK QfV Qub QcF QDp Qib QrM QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd QaVe.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay Qam Qa1 Qag QQ Qaa QbC Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qjp QdJ Qdm Qbk QaT QeL QbE QaB QayT Q8O Qawt QT7 Qmz QaJ Qx8 QcQ Qca.

Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=
if Yd3 p then[]else
match p with
|panLang.Seq a b|panLang.If _ a b=>preceding_calls a++preceding_calls b
|panLang.While _ b|panLang.Dec _ _ _ b=>preceding_calls b
|panLang.DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
|panLang.Call _ f _=>[f]
|_=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
|S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(YcLo f)++tail)
|_,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition YfgS(p:prog 64):bool:=
match p with panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")|_=>false end.

Local Example ext_after_initialization:
forallb(cut_entry Yd3 YfgS before_name)(functions guestAst)=true/\
Ye7 Yd3 YfgS before_name QG.entry_call=true/\
Ye7 Yd3 YfgS before_name(Yh guestFn_ext_code_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque functions keeps_key Qah.entry_ok forallb.
Local Opaque evaluate guestAst Yi.

 
Theorem YOh input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)s ->
reached(Yh guestFn_ext_code_of)s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ext_after_initialization as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yak _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End QbHN.

Module QVE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj.

Import Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qar.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbd QcF Qbs Qbj QaI Qaq Qas QaQ Qad Qbt QaW Qae.
Import SourceSemantics Parameters.
Import Qcw Qcv Qah Qau Qan Qaj Qdy QaM Qais QfQ QQ QcB Qai Qaf Qao QJ Qcq QMI QaI QN QdF QG Qad Qgm Qkc Qf7 Qae Qgg Qaq.
Import SourceSemantics.
Import QQl Qcw Qj0 QcB Qdv Qjb Qnd Qh8 QVR QcF Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq QaI Qfi QlS Qbp.
Import Ast HostMemory.
Import Qb1z QaB QT QU Qau Qan Qaj Qu4 QQ Qab QbL Qgr Qac Qag QJ Qfd QgB Qaa Qbj QaI QN QdF Qqd QG Qad Qbp Qae Qam.
Import asm.
Import Qat QaE QpC Qgl Qak Qa1 QhR Qc0 Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qaa Qav QcA QgM Qaj Qgp QiT QbF QnE QG QbI QCg Qqa QtD QEr QDF QCq.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qah ProtectedGlobal.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw QDq QRZ QS6 QeP QcN QbG QbZ QaF Qadb Qb9 QUT Qfi Qbb QpK Qadc QjI QHk QzW Qacx Qte Qacy QfB QuD.


Import Qbd QY QZ QaH Qaw Qas Qad QaW Qcp QSK QaB QT QU QQ QnT Qab QJ Qac QN QaQ Qae Qno Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import Qaam Qacu Qbz Qail Qoh Qaid Qaih QPZ QaA Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK Qg6 QUm QsN QWF Qgr Qbj Qbp QPD Q47 QR1.
Import extra.
Import Qag QcD QaP QaO QbJ QaG QZ QgT Qfl QdT Qdd QaK Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QiO QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qak Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qa9 Qan Qab Qdi Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj Qbp QUm QWF.

Import QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw QZA QN QT Qae Qad Qbf QBb QsS Qfo Qam Qxo QzF Qc5 QbL QaB QaS Qah QHj Q2Q Q1w Qfg Qdo Qvp Qaf QG Qau QQ QacR Qbw QJ QaN QaD Qaw Qac QU Qb9L Qb9K QOh QgB Qqd QOd QbT.
Import option.

Import Qa3 ProtectedGlobal Qdk QaL Qag QaE.
Import Qyp Qaj8 QJ8 Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3 QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qa1 Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl QjX QmN QG Qaj Qau.


Import QfQ QfM Qsh Qbv.
Import QbX Qaf Qbu ProtectedGlobal.
Import Qah Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN Qam Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QdU Qdt Qaw QfG QgM QaP Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qad QaCn Qae QeX Qlw Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import Qb9s Qb9v Q68 Q1A QbA6 Qib.



Import Qi3 Qjq QaL QkF QcW.


Import Qhz Qa8 QhL QeY Qlu QkW QiV.

Import QdH QQC QSo.

Import QUU QU7 QVb Qi8.

Import Qkf Qeo QxW QV9 QVu QIu QpC QPs QI8.

Import Qmw Qae6 QSp QSy Qkr Qad4 QGi QkD QpU.




Import Qbp.




Import QJa QJe QII QK3 QqB QKy QlJ.



Import QXS Q0Q Q1a Qaqc Qaqd QVx Qbd QaW QaA Qbb QaI Qd5 Qbj QR3.

Import QbCw Qiw QbD7 QbCy QCd QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 QlH QUX QbDA Qu1 QbDF QbDJ QbDL Q0y Qx7.

Import QbDK QFZ Qa62 QbDI QqM Q0Z.


Import Qon QhY Qkd Qx6 QhP Qh2 QDW QbDM.

Import Qn5 Qlc QbDN Qjs QbDO Qpm QDx QbA9 Q5f QdL.

Import QGQ Qnr Qzm Qrb QwR QwY QnO QbZ QHS QNm QA5 QJp QkA QcO Qa4 QHT QO6 QN4 Qym QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qd3.


Import QjZ Qkm Qaq QbB Qai.

Import QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QbDT Qxm QjU Q48 Qjt QbDV Qj4 QqG QBp Qkl Qk4.


Import QbEQ QbEP QAM QdQ Qat QaE Qcm Q3k Qc4 Qpd Qb8 QIg QUL QYE QJN QAt QxX QSN.

Import QnH QbDa Q4m QaR QmS Q5m QTS QbDb QSk Qaz QTL QCi Qcz Qnz QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 QMT QoU QO1 QadS QiP QsJ QDa QEk QGK Qad QbBO QoN QoA Qsk QU8.

Import QFh Qcy Qh9 QAC QN6 Qmi QW4 Qgy QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QdG QbAw QbAv.

Import QlL QMS QuA Qnc Qda QAf QoQ QiT Qgp Qkg Qqi QaO QBk Qj7.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import Qq7 Qa1 MessageFields.

Import QbT QaM Qy3 QfN QkN QbDX QRN.

Import QN2 QzA QWH Qyy QAw QVT QRq QdM QaH QaS Qae QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 Qk5 Qet.

Import Qzg QjE QaN Qog Qay Qe8 Qel QaKt Q2y Qa7b.


Import QRT QqE Qwe Qa9c QC2 QlW Qch QjP QxQ Qbr QbEO Q7S QQ1 QcK QaB Qbi Qbh.


Import Qvg QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu QbI QEW QOa Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 QNZ Qps Qjo QhB Qac.

Import QaU Qah Qrg QbX Qkn Qa9S QnV Qbm QaJ Qa9T.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y QiN QbU QpO Qjv QLD Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7 Qa3 QQu Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O QbES QT3 QJd QbET QVy QbEU QXU QbEV QbEW Qke Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QY Qe3 QdQ Qr6 Qb7 QaL Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ QnO QGe Qac QaB Qay Qam Qnr QaJ QeF Qab Qps QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QbBs QbC6.
Import Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU QdX QhP QqB QbM QdH QaF QQ Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7.
Import list.
Import QbCr QqB QbCs QbCt QbCu QTj Qgy Qd3 QUy Qb3 Qbw QAt Qcu QeN QaR Qet QbP Qfb QDa QiP QsJ QGK QwG QPM QoN QfN QN2 Qk2 QqA QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qe5.

Import QjK QpO.

Import QhR Qim Qav Qhq Qig QaP QfU.

Import QcZ QX0 Qk4 QQt QFo Qgp QaD Q1G Qnc QTJ.

Import Q3j QaS QT QN QU QY Q0P Qaw QTe QQk Q2W QaG QaK Qnu Qak QQ Qa6 Qap QZ.
Import QOF Q3G Q2a QbF QbK QbZ QYn QX3 Qda ProtectedGlobal Qa3 Qac.
Import QJA QKS Qyy QYO QAw.
Import ffi.
Import QBu Qwr QxS QGE Qvf Qep Qfa Qta QBW QBX QFt QGd QjQ Qye QiN QF9 QFR Qgn Qi8 QbY QGx QIs QzB QqN.



Import QqR QcP QDY QnV Q0s Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLI Qf0 Qb9y QYC Qy0 QbK Qgh QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe Qb9h QbA2.

Import Q2f QgO QiX.


Import Qn6 Qd5 QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS QoA.


Import Qmi Qsk QbAB Qf4 Qxi QkT Qu1 QbAO QbAN QbA6 QOK QwI QeX Qmk QgT Qgv Qn8 QiZ Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI Qoe.

Import Qxy QaCj Qlt Qec Q5s QRq Q58 Q5e QaBh QaO QSs QFs Qyy QR4 QRt QSd QvH QSe Qys QLq Qgf Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QeT QWm QWb QoX QfB QpK QW9 QV3 QW0 Ql2 QabT QfK QXI Q3h QUT QabZ Qabd Qaba Qib Qdo QbEV QbEW QdL QI8 QIu Qbc Qacq QadB QadC QadD QUx QaAD Q6j Qaqx QtM Qqx Qj8 QgA QXx QbBw QbBb Q7F Qrs QaMi.

Import QbDa QbCU Q4m QgF QkM QbCO Qd3 QUy QDS QwH QaR QbP QIi QuC Qxa QdE QhQ QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qo2 Qb4A QPb QPM QoN QN2 QGK Qkm QVx QiD Q1X Qb7X QbEu QQT.

Import QjH Qmp QMH QPY Q1W QvI QacJ QaZX Q8M Qde Qcn QaEy Qfc Qiw QLE QTJ Qjt QjU QaqR Qd9 QU6 QVF QkS.

Import Qiy Ql9 Qce Qb7 QdO Qro QKL QL9 Qk1 QN6 Qqm Qcz Quj Qda QcO Qg7 QgN QgH Qd4 QPK QnO Qgy QaU Qt7 QI2 QlL QwJ QdP Qbq Q1l Qjy QmD QNg QbEw QbBO QfN QsJ QbDT QRN QiP QwM Qdk Qnc QdK QaqS Qj4 QdG QU8 QwG Qet Qb3 Qcy Qh9 QkA QFh QWI QeN Qzg Q2G QIl QPZ QaV Qgo QfD Qg5 QgX Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qf2.
Import QfC Qam Qa1 Qag QbC Qdb Qfs Qf1 Qdi QeB Qbx QaY QbN Qab QcT Qey Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qc8 Qfz Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ Qb2 Qcl QfZ Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qx1 QgG QcW QSJ Q7m Q5P Qf8 QYN QiW Q7J Q8k QwC QYU Q6i Q7K Qun QXy QwP QWF QUm Q8N Q8Y Q9c QpC Qgl QhR Qc0 Qba QwW QBz Qmd QiG Qa0 Qog QqM Ql5 Qkl QnE Qq7 QcD QBN Qk4 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq Qa3 QoQ Qkg Qbh QCD QDB QiU QDw Qfi QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk QBp QkG QGT QjE.

Import QYd Qadq QBJ QajI QajN QajR Q8Z.


Import Q8D QajE.

Import Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU QEN QadY Qbg Qadl.

Import QEs QFc Qhz Q2H Qbf Q5l Qadp QXn QLf Q8j QajX Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA QaL Qb4 QaX Qrb Qa4 Qbe QbF2 Qk3 QbGi QbEP QbGj Qaf Qaa QbGk QbGn QQH QAh Qf5 QbGo QbGp QbGg QoU QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qjv QkN QbH3 QbH4.

Import QbH5 QbH6 Qps Qcm Qjo QbHI.

Import QbEt QbEv QU QaZ Qaw Qig Qay QbD QdU Qdt QcK Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll QFo QvU.


Import Qdy Qr4 QjW QV7 QeZ Qbd QY QjI QM8 Qg6 Qbb Qac Qb9 QbQ Qad Qbt QaW Qcp QbEX QPD Qxe QbJ Qfd Qad5 Qgw Qsg QD8.

Import Qaj QG Qiu QVw Qdh QbEr Qbn Qa6 Qan Qai QbH Qav QakH Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi QN Qk5 QJ Qa7 Qbi.

Import QD5 QQ1 QT3 QJd QXU QbEU QCd QbEs Q0R Qke QbB QDx Qpm QRR QGt Q2u Q2I Qae QVk Qid Q8H Qi2 QIK QIf QdH Qb9a QO5 Qqj QakQ QoR Qwb Qpd Qfb QzR Qnw QR1 QDq QRZ QS6 QeP QaQ QcN Qas QbG QbZ QaF QgB QaH Qak QadZ QDr Qadj Qadk Qada Q9G QbM Qd8 QOs QO4 Qaz QgL QG8 QVB QajT QajU QgD QmG QSK QWc QkE QqH QGL QSW Qfv QWE QdX Qn5 QQZ Qqn Qmc QhE Qb8 Qbo QcH Qe8 Qkw Qwe Qnk Qii QjR QhY Qyx Qyr Qcg Qgr QaiZ.

Import QbHJ Q7w Q25 Qaia Qbs Qaan QaA Qaq QMI QaI Qr2 Qaiv QeI Q8I Q7L Qaix Qaj1 Qaj4 QOd Qjl QbT Qeb QMe Qbp Qbj Q1c Qaiw QcE Qjp QdJ Qdm Qbk QaT QeL QbE QaB QayT Q8O Qawt QT7 Qmz QaJ Qx8 QcQ Qca.

Import QjA QbHL QbHM QbHN.

Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem YfgT input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
rj_inv o ev rec tail l bs tx msg fence first ef.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yji ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by(left;exact(conj High Fit)).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YNs input ctxt s0 k en z v1 lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)N Ien RMen Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
destruct(YfgR input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(Yji z u1 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)as I1.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yji last1 ef o root stack ev rec tail l bs tx msg fence first N Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Yji u1 en2 o root stack ev rec tail l bs tx msg fence first N eq_refl I1)as Ien2.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YfgN en2 z2 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first v2 N Ien2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Iz2.
apply(Yji last2 last1 o root stack ev rec tail l bs tx msg fence first N Ft2).
assert(Ck:Yef(effect_function YcH 1)(panLang.Return(panLang.Var Local(strlit "c")))=true)by(vm_compute;reflexivity).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
exact(Ytc u2 last2 o root stack ev rec tail l bs tx msg fence first _ 1 _ Ck(path_mapped _ _ _ _ Mx Next2)N
(Yji z2 u2 o root stack ev rec tail l bs tx msg fence first N eq_refl Iz2)Tail2 Logic.I).
Qed.

Import QbHJ QVB QmG QajU.
Local Opaque Yi guestAst evaluate.
 
Theorem YfgU {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first buf r addr ret:
YH ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YfO t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ydbl en fin bs pl rows n bo arr tx log builder msg fence first buf warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yw8 s en _ _ C eq_refl eq_refl eq_refl eq_refl)(or_introl eq_refl)eq_refl S152 M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
exact(Yi3 fin t _ _ FrT Cf).
Qed.

 
Theorem YfgV {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first buf r addr c ret:
YH ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->YfO t tx buf.
Proof.
intros Fr RM C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(panLang.If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Yi3 u t _ _ EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YfgU en fin ev bs pl rows n bo arr tx log builder msg fence first buf r addr rv Fr
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yw8 s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Ev S168 S152 eq_refl WCall)as Cf.
exact(Yi3 fin u _ _ Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact C.
Qed.

 
Lemma YfgW {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c buf:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YfO s tx buf ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(Yxz,s)=(None,t) ->YfO t tx buf.
Proof.
intros M(N&Ix&LF&LH)C Addr Cw E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YfgV en z ev bs pl rows n bo arr tx log builder msg fence first buf a(ev+n2w 240)%w c rv Fr
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(Yw8 s en _ _ C eq_refl eq_refl eq_refl eq_refl)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(Yi3 z t _ _ Ft Cz).
Qed.

 
Theorem YfgX input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
Yef(effect_function YcH 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
Yaj bs tx ->
reached QG.entry_call start fb h ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yffx _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1&l1&S1&M1&B1&R1&F1)];[exact Done|apply(Yji l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(Yffy _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Yji l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(Yffz _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3&l3&c&S3&M3&B3&Loc3&R3&F3)];[exact Done|apply(Yji l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Ytc u3 l3 h root stack ev rec tail l bs tx msg fence first chg 2 _ Cc M3 N I3 E Lf). }
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
destruct(Yfg0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
pose proof(YfgW u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yji last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfgT input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(Yi3 u5 en _ _ eq_refl Cache5)(YdM u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Ytc u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(Yji z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

Definition size_tail:prog 64:=match site[nested;nested;nested;right_seq;right_seq](Yh guestFn_op_extcodesize)with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YBo:prog 64:=match site[nested;nested;nested](Yh guestFn_op_extcodesize)with panLang.Seq p _=>p|_=>panLang.Skip end.
Example op_extcodesize_shape:Yh guestFn_op_extcodesize=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq YBo(panLang.Seq Yxz(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]size_tail))))).
Proof. reflexivity. Qed.
Example size_checks:Yef(effect_function YcH 3)size_tail=true/\Yef(effect_function YcH 2)YBo=true/\
keeps_local(strlit "addr")YBo=true/\keeps_local(strlit "c")YBo=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem YfgY input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yaj bs tx ->
reached QG.entry_call start(Yh guestFn_op_extcodesize)h ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_op_extcodesize,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YfgX input ctxt s0 k _ YBo size_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodesize_shape Ct Cc Ka Kc Order).
Qed.

 



 
End QVE.

Module QbHO.
Import asm.
Import QaB Qae Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ Qaa QG.
Import SourceSemantics.
Import QbEq QbEs Qjl QkE QbP QqH Qke QaU Qap QdX Qn5 QdH Qfv QgL Qa8 Qan QaV Qaj Qab QY QaF Qyr.
Local Opaque evaluate guestAst Yi.

Import QjA Qiq QfM Qax Qcz Qav Q9G QbEx QajU Qpa QmG Qbo Qac Qad.
Import extra.
Import QbGR Q8Y QVE QbM.
Theorem YfgZ input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Y8 en ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
Y8 z/\(Yad en ev ->Yad z ev) /\exists aa ak,Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena(N&J&LF&Ix&Handles)Key Hi Fit Run.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
assert(Setup:YfR en ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(YeV en ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Ix as(R&Cache&Ac&Bl).
pose proof(YaO _ _ _ _ Site)as Ck;rewrite Run in Ck.
pose proof(YfgT input ctxt s0 k en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first target D
(Yn _ _ _ _ _ _ Sys Site)U P(N.le_trans _ _ _ Time Ck)Sponge N J R Cache(conj Ac Bl)Order Key Hi Fit Run)as Jz.
pose proof(Yddd input ctxt s0 k sys en z lower target v bs pl rows n bo arr tx log builder msg fence first D
Sys Site U P Time Sponge R Bl Ac Cache Order Key Hi Fit Run)as Iz.
destruct(Yfek input ctxt s0 k sys en en z target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys Site(reached_root _ _)U P Time Sponge Ix Order Key(or_introl(conj Hi Fit))Fr Fr(N.le_refl _)Setup Handles Run)
as((Az&_&St&_&aa&ak&Lz) &Hz&Buf).
split;[exact Az|split;[exact Buf|]].
exists aa,ak;exact(conj N(conj Jz(conj(conj St Lz)(conj Iz Hz)))).
Qed.

Theorem Yfga input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->
Y8 en ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
exists aa ak,Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Hi Fit Run.
exact(proj2(proj2(YfgZ input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run))).
Qed.
End QbHO.

Module QbHP.
Import asm.
Import QaB Qae Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ Qaa QG.
Import SourceSemantics.
Import QbEq QbEs Qjl QkE QbP QqH Qke QaU Qap QdX Qn5 QdH Qfv QgL Qa8 Qan QaV Qaj Qab QY QaF Qyr.
Local Opaque evaluate guestAst Yi.

Import QjA Qiq QfM Qax Qcz Qav Q9G QbEx QajU Qpa QmG Qbo Qac Qad.
Import extra.
Import QSW QQZ Qii Qeo Q0Z Qyx Qqn QJs Qam QjR QD8 Qbg Qfv.

Import QXV QbHK QbEq Qnk Qbq QcH Qe2 QeF Qau QeI QbT Qjl Qbj.

Lemma Yfgb {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first:
Yl y=Yl x ->
(exists a b,Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x) ->
exists a b,Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Frame(a&b&B);exists a,b;exact(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame B).
Qed.

Lemma YO1 {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
evaluate(stmt,x)=(r,y) ->YaW r ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Check M(N&J&LF&LH)Run Good.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
split;[exact N|split;[exact(Ytc x y o root stack ev rec tail l bs tx msg fence first stmt fuel r Check M N J Run Good)|split]].
- exact(Ysc stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr LF Run Good).
- exact(proj2(YqG stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr(conj(proj1 LF)LH)Run Good)).
Qed.

Import QbHO.
Definition YwD(ext:bool):=if ext then strlit "ext_code_of" else strlit "get_account".
Definition YAW(ext:bool):=Yh(if ext then guestFn_ext_code_of else guestFn_get_account).
Definition YPX(ext:bool):=if ext then Comb[One;One]else One.
Theorem Yfgc input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(if ext then strlit "code" else strlit "a")(YPX ext)(YwD ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
(Yef(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
exists aa ak,Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgD _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done&_)|(u1&l1&_&S1&M1&B1&_&_&_&R1&F1)];[exists a,b;exact Done|apply(Yfgb h l1 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F1)].
destruct(Yffy _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&A2&_&R2&F2);apply(Yfgb h l2 l1 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F2).
destruct(YfgE _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done&_)|(u3&l3&c&S3&M3&B3&_&_&Loc3&R3&F3)];[exists a,b;exact Done|apply(Yfgb h l3 l2 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exists a,b;exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b chg 2 _ Cc M3 B3 E Lf). }
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start Yxz u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&_&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YwD ext)=Some([(strlit "addr",One)],(YAW ext,YPX ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(YwD ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhN(YwD ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yfgb h last l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YAW ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(Post:exists a1 b1,Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(Yfga input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
destruct Ben as(_&_& (_&Len) &Hen).
destruct(Yfas input ctxt s0 k sys en z(ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(YaM _ _ _ N)as((_&Gap&_) &_);lia)Body)as(Hz&Lz).
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1&b1&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exists a1,b1;exact(YO1 h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct
(path_mapped _ _ _ _ Ms Next)(Yf6 h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)Tail Lf).
Qed.
End QbHP.

Module QbHQ.
Import asm.
Import QaB Qae Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ Qaa QG.
Import SourceSemantics.
Import QbEq QbEs Qjl QkE QbP QqH Qke QaU Qap QdX Qn5 QdH Qfv QgL Qa8 Qan QaV Qaj Qab QY QaF Qyr.
Local Opaque evaluate guestAst Yi.

Import QjA Qiq QfM Qax Qcz Qav Q9G QbEx QajU Qpa QmG Qbo Qac Qad.
Import extra.
Import QSW QQZ Qii Qeo Q0Z Qyx Qqn QJs Qam QjR QD8 Qfv.

Import QXV QbHK QbEq Qnk Qbq QcH Qe2 QeF Qau QeI QbT Qjl Qbj.

Import QbHP Qbg QbM.
Definition copy_bindings(q:prog 64):prog 64:=
(panLang.DecCall(strlit "av") (Comb[One;One;One;One]) (strlit "stack_pop") []
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked") [(panLang.Var Local(strlit "av"))]
(panLang.DecCall(strlit "mstart") (Comb[One;One;One;One]) (strlit "stack_pop") []
(panLang.DecCall(strlit "cstart") (Comb[One;One;One;One]) (strlit "stack_pop") []
(panLang.DecCall(strlit "size") (Comb[One;One;One;One]) (strlit "stack_pop") []
(panLang.DecCall(strlit "n")One(strlit "sat_word") [(panLang.Var Local(strlit "size"))]
(panLang.DecCall(strlit "w")One(strlit "words_of") [(panLang.Var Local(strlit "n"))]
(panLang.DecCall(strlit "x") (Comb[One;One]) (strlit "extend_memory_cost1") [(panLang.Var Local(strlit "mstart")); (panLang.Var Local(strlit "size"))]
(panLang.DecCall(strlit "acc")One(strlit "access_gas_cost") [(panLang.Var Local(strlit "addr"))]
(panLang.DecCall(strlit "cost")One(strlit "add_sat") [(Op asm.Add[(panLang.Var Local(strlit "acc")); (panLang.Const(n2w 100)); (Panop panLang.Mul[(panLang.Const(n2w 3)); (panLang.Var Local(strlit "w"))])]); (RField 0(panLang.Var Local(strlit "x")))]q)))))))))).

Import Q1K.
Lemma YAK {F}(x y z:state 64 F)ev:
meter_cells x y ev ->meter_cells y z ev ->meter_cells x z ev.
Proof. intros A B i I;exact(eq_trans(B i I)(A i I)). Qed.

Import QOu.

Lemma YMa {F}(s t u:state 64 F):
Yle s t ->Yle t u ->Yle s u.
Proof.
intros(G&D&B&W)(G' &D' &B' &W').
refine(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)_))).
intros a I;exact(eq_trans(W' a I)(W a I)).
Qed.

Theorem Yfgd {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
mapped h ->Yad h ev ->Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells h t ev/\Yle h t) /\Yad t ev \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(meter_cells h u ev/\Yle h u) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=>Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(meter_cells h t ev/\Yle h t) /\Yad t ev \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(meter_cells h u ev/\Yle h u) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[(Fin& (K&H) &Bt)|(u&last&c&A&M&Buf&I&K&D&C&E&Eq)].
- left;split;[exact(Yf6 h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(Yad(Yl y)ev);rewrite Frame;exact Bt].
split;[|exact(YfgA h x y Frame H)].
intros i Off;unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:Yle h h)by(repeat split;intros;reflexivity).
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YfgD _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done& (K&H) &Bt)|(u1&l1&v1&S1&M1&B1& (K1&H1) &Keep1&L1&R1&F1)];[left;exact(conj Done(conj(conj(YAK h h _ ev G0 K)(YMa h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(YAK h h u1 ev G0 K1)as G1.
pose proof(YMa h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(YfgG _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2& (K2&H2) &Keep2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(YAK h u1 u2 ev G1 K2)as G2.
pose proof(YMa h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(YfgD _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)
as[(Done& (K&H) &Bt)|(u3&l3&v3&S3&M3&B3& (K3&H3) &Keep3&L3&R3&F3)];[left;exact(conj Done(conj(conj(YAK h u2 _ ev G2 K)(YMa h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(YAK h u2 u3 ev G2 K3)as G3.
pose proof(YMa h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(YfgD _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)
as[(Done& (K&H) &Bt)|(u4&l4&v4&S4&M4&B4& (K4&H4) &Keep4&L4&R4&F4)];[left;exact(conj Done(conj(conj(YAK h u3 _ ev G3 K)(YMa h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(YAK h u3 u4 ev G3 K4)as G4.
pose proof(YMa h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(YfgD _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)
as[(Done& (K&H) &Bt)|(u5&l5&v5&S5&M5&B5& (K5&H5) &Keep5&L5&R5&F5)];[left;exact(conj Done(conj(conj(YAK h u4 _ ev G4 K)(YMa h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(YAK h u4 u5 ev G4 K5)as G5.
pose proof(YMa h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YfgF _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Good)
as[(Done& (K&H) &Bt)|(u6&l6&v6&S6&M6&B6& (K6&H6) &Keep6&L6&R6&F6)];[left;exact(conj Done(conj(conj(YAK h u5 _ ev G5 K)(YMa h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(YAK h u5 u6 ev G5 K6)as G6.
pose proof(YMa h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YfgF _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Good)
as[(Done& (K&H) &Bt)|(u7&l7&v7&S7&M7&B7& (K7&H7) &Keep7&L7&R7&F7)];[left;exact(conj Done(conj(conj(YAK h u6 _ ev G6 K)(YMa h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(YAK h u6 u7 ev G6 K7)as G7.
pose proof(YMa h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YfgF _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Good)
as[(Done& (K&H) &Bt)|(u8&l8&v8&S8&M8&B8& (K8&H8) &Keep8&L8&R8&F8)];[left;exact(conj Done(conj(conj(YAK h u7 _ ev G7 K)(YMa h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(YAK h u7 u8 ev G7 K8)as G8.
pose proof(YMa h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(YfgE _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)
as[(Done& (K&H) &Bt)|(u9&l9&v9&S9&M9&B9& (K9&H9) &Keep9&L9&R9&F9)];[left;exact(conj Done(conj(conj(YAK h u8 _ ev G8 K)(YMa h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(YAK h u8 u9 ev G8 K9)as G9.
pose proof(YMa h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YfgF _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Good)
as[(Done& (K&H) &Bt)|(u10&l10&v10&S10&M10&B10& (K10&H10) &Keep10&L10&R10&F10)];[left;exact(conj Done(conj(conj(YAK h u9 _ ev G9 K)(YMa h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(YAK h u9 u10 ev G9 K10)as G10.
pose proof(YMa h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QbHQ.

Module QbHR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import Qs4 Qady Qbg Qti QsQ QsM Qhw Qr5 Qii Qak Qr1 Qdt QlI Qc0 Qbn QhR Qh2 QZ.
Local Opaque Yi evaluate.
Import QbCZ QVd Qba Qgn Qar5 QbM Qd8 Q7E QM7 Qa8v Qav QaU QbCd QbCe Qff Qar6.
 
Theorem Yfge {F}(s t:state 64 F)rv ev(base:word 64)a b c d h i j k:
mapped s ->YH ev ->YF s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
Ydy s ev ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
Ydy t ev.
Proof.
intros M Fr Ev Bs Sa Sz(len&Len&Al)Run.
destruct(Ytu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YdJH s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yql _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord YjY))as[->|NE];[eexists;reflexivity|].
destruct(Y9T aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(Ydk _(YbQ 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(YJV gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
 
destruct(Yql _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(Yc9,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite<-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YQ _ gen z2 _ Cr2(YQ _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YF een ev)by(unfold YF;now rewrite Ge).
destruct(YdJE _ _ _ _ Tail4)as(Mt&Gt).
assert(L:Yj een ev 32=Word len)by(unfold Yj;rewrite Ne by auto;exact Len).
rewrite<-(n2w_w2n len)in L;rewrite<-(n2w_w2n dl)in X.
pose proof(expansion_result_length een z3 ev(w2n len)(w2n dl)v3 Me Fr E L X Cr3)as Result.
exists(n2w(w2n len+w2n dl));split.
- unfold Yj;rewrite Mtl,Elast;change(memory u(ev+n2w 32)%w=Word(n2w(w2n len+w2n dl)));rewrite Mt;exact Result.
- rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod(w2n len+w2n dl)18446744073709551616 ltac:(discriminate))as Mod.
pose proof(N.div_mod(w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod(w2n dl)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt((w2n len+w2n dl)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.

Lemma Yfgf {F}(s t:state 64 F)ev args p ls rt r:
mapped s ->YH ev ->YF s ev ->Ydy s ev ->
QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Ydy t ev.
Proof.
intros M Fr Ev Len Enter Run Flow.
destruct(YfMz s args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yfge entry t rv ev base a b c d h i j k M Fr Ev Base Start Size Len Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
apply(YrQ s t ev Len);rewrite(f_equal fst(YfMy entry t ex(proj1 M)Run):memory t=memory entry);reflexivity.
Qed.
End QbHR.

Module QbHS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeo Qe2 QY QT Qah QU Q1a Q0Q QeZ Qfb Qb3 QtM QaJ QZ Qap QJe QJa QlJ QGQ QII QXS QaU Qa1 Qbq QQ Qbc Qbm QeF QaE QKy Qag QN Qat QkM Qgy Qae.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yfgg {F} stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->
Yj t ev 32=Yj s ev 32.
Proof.
intros Check M Fr Gap Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:YlN ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;
rewrite Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YtZ s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&L&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
exact(YfAn stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Class Run Flow).
Qed.

Lemma Yfgh {F}(s t:state 64 F)ev rec op:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->
Yay z ev rec/\Yj z ev 32=Yj s ev 32) ->
evaluate(YA,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=Ya0 s op)in*.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Before);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(proj1 Lz)as(E&C&Empty&_).
destruct(Qgy.exception_table_frame entry u ev rec err v Mz Empty E C Fr Gap Arg Body)as(_&Keep).
rewrite<-Before;unfold Yj;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
apply Keep;split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;rewrite O in Eq.
+cbn in I;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
+rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem Yfgi {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yay s ev rec ->evaluate(YPn,s)=(r,t) ->Yaf r ->
Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCN s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCP s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQu,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCO x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCQ x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:Yay u ev rec).
{ apply(Ye1P s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yz)with scratchStart in Fit;lia]. }
assert(Flow:YaW r)by(destruct r;exact Good||exact Logic.I).
pose proof(Yfgg YQu u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Keep.
unfold Yj in*;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Keep,Outside;[now rewrite Mem|right].
change(w2n Yz)with scratchStart in Fit.
destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yfgj {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yay s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->Yj t ev 32=Yj s ev 32.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVB s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Yfgg _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Good).
- pose proof(YYV(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(Yfgg _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhE s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(eq_trans(Yfgi u t ev rec hp nbytes r(YQ _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)Before).
Qed.
Theorem Yfgk {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Yay s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yj t ev 32=Yj s ev 32.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YbtH b Range)as L.
unfold routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtK b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
unfold Yj;rewrite(f_equal fst End:memory t=memory u).
exact(Yfgj en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G).
Qed.
End QbHS.

Module QDf.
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
Import Qeo QbHR QbHS Qe2 QY QT Qgw QeZ Qb3 QtM Qff QaJ QZ Qap QbM QaU QtZ Qbq QQ QbCe Qnt QN3 QE0 Q4w Qbm QeF QaE Qao Qbw Qag QN Qat QkM Qu5 Qnz Qgy QbCA Qav.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Definition Yh4 {F}(x:state 64 F)ev rec:=Yay x ev rec/\Ydy x ev.

Lemma Ywj {F}(x y:state 64 F)ev rec:
Yy y=Yy x ->Yh4 x ev rec ->Yh4 y ev rec.
Proof.
intros D(W&L);split;[exact(Yer x y ev rec D W)|].
apply(YrQ x y ev L);now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma Yfgl {F} stmt(origin:state 64 F)ev rec:
mapped origin ->YH ev ->w2n rec+104<=w2n ev ->
forall site f args,YcH f=true ->YN site f args ->
YcE stmt origin(fun z=>Yh4 z ev rec)site f args.
Proof.
intros M Fr Gap site f args Check Here s p ls rt o u At(Live&L)Enter Body Good.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Class:YlN ev rec(ev+n2w 32)%w).
{ split;[right;lia|intros i I E;apply(f_equal w2n)in E;rewrite O in E;cbn in I;
rewrite Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia]. }
assert(Apart:YtZ s ev(ev+n2w 32)%w).
{ intros b c B C;destruct(proj2(proj2(proj2(proj1 Live))))as(base&h&cap&fp&top&B' &_&C' &_&_&_&Side&_).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;right;lia. }
destruct(YB6 stmt origin ev rec _(memory s(ev+n2w 32)%w)M Fr Gap Class
site f args Check Here s p ls rt o u At(conj Live(conj Apart eq_refl))Enter Body Good)as(Next&_&Keep).
exact(conj Next(YrQ s u ev L Keep)).
Qed.

Lemma Yfgm {F}(e y:state 64 F)ev rec o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->Yh4 e ev rec ->
evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaW o ->Yh4 y ev rec.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(YfNc e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>Ywj x z ev rec E)_ _ _ Live Run Flow).
- intros root site Here;exact(Yfgl root e ev rec M Fr Gap site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W&L)Bx Ax En Ru Fl.
split;[exact(proj1(YfN0 x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(Yfgf x u ev args p ls rt o' Mx Fr(proj1(proj1 W))L En Ru Fl).
- intros x o' z Mx(W&L)E Fl.
assert(Ch:Yef(effect_function YcH 8)YfN3=true)by(vm_compute;reflexivity).
split;[exact(YYV _ x z ev rec 8 _ Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(YrQ x z ev L(Yfgg _ x z ev rec 8 _ Ch Mx Fr Gap W E Fl)).
Qed.

Theorem Yfgn {F}(s t:state 64 F)ev rec(op:word 64)f body:
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(Ya0 s op)))=(o,y) ->YaW o ->Yh4 y ev rec) ->
eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->
evaluate(YA,s)=(None,t) ->Yh4 t ev rec.
Proof.
intros(cost&R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Yh4 z ev rec).
{ intros z r Run Good.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(YyN en z _ _ _(fun x=>Yh4 x ev rec)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>Ywj x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Al);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Qgy.exception_table_frame entry u ev rec err v Mz Empty Ev Cur Fr Gap Arg Body)as(_&Kept).
apply(Ywj u t ev rec(f_equal(@Yy _)End));split.
+exact(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body).
+apply(YrQ z u ev Al);apply Kept.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq.
*cbn in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
*rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yfgo {F}(s t:state 64 F)ev rec:
eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yad s ev ->Y8 s ->Yh4 s ev rec ->evaluate(YA,s)=(None,t) ->Yh4 t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct YfNp as(Route&Fn).
apply(Yfgn s t ev rec(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(Yfgm(set_locals FEMPTY(dec_clock(Ya0 s(n2w 81))))y ev rec o M Fr Gap Buf Arena Live Body Flow).
Qed.


Lemma Yfgp {F}(e y:state 64 F)ev rec cur gas o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
Yh4 e ev rec ->evaluate(YdJJ,e)=(o,y) ->YaW o ->Yh4 y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfOc e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>Ywj x z ev rec E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Yfgl root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx(W&Len)Bx Ax En Ru Fl.
split;[exact(proj1(YfN0 x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(Yfgf x u ev args p ls rt o' Mx Fr(proj1(proj1 W))Len En Ru Fl).
- intros x z Gl W Bx Sx Sz(_&Len).
exact(conj Sz(YrQ x z ev Len(YfOg x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.

Theorem Yfgq {F}(s t:state 64 F)ev rec cur gas:
eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
Yh4 s ev rec ->evaluate(YA,s)=(None,t) ->Yh4 t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(Yfgn s t ev rec(n2w 83)_ _(YfOW false)(YfOX false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(Yfgp(set_locals FEMPTY(dec_clock(Ya0 s(n2w 83))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Lemma Yfgr {F}(e y:state 64 F)ev rec cur gas o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
Yh4 e ev rec ->evaluate(wide_body,e)=(o,y) ->YaW o ->Yh4 y ev rec.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfOt e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>Ywj x z ev rec E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Yfgl root e ev rec M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx(W&Len)Bx Ax En Ru Fl.
split;[exact(proj1(YfN0 x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))|].
exact(Yfgf x u ev args p ls rt o' Mx Fr(proj1(proj1 W))Len En Ru Fl).
- intros x z Gl W Bx Sx Sz(_&Len).
exact(conj Sz(YrQ x z ev Len(YfOg x z ev rec Fr Gap W Bx Sx 32 ltac:(lia)))).
Qed.

Theorem Yfgs {F}(s t:state 64 F)ev rec cur gas:
eval s Yaq=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
Yh4 s ev rec ->evaluate(YA,s)=(None,t) ->Yh4 t ev rec.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(Yfgn s t ev rec(n2w 82)_ _(YfOW true)(YfOX true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(Yfgr(set_locals FEMPTY(dec_clock(Ya0 s(n2w 82))))y ev rec cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
End QDf.

Module QbHT.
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
Import Qeo QDf Qo2 QUX QKI QJs QyK QT QU Qgw Qh7 Qb3 Qh2 Qff QaJ QZ Qap QbM QbCE Qx6 QaU Qbq QQ Qbm QeF QdL QbC8 QbC3 Qi7 QiR Qab QaE QDS Qao QJ Qbw Qag Qiu Qaa QN QG Qat Qd8 QD8 Qu5 QDe Qam QlH Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yfgt {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,(f=strlit "stack_pop" \/f=strlit "charge_gas") ->YN site f args ->YcE(output_body rev)e P site f args) ->
(forall u z amount rv,reached QG.entry_call start Yc9 u ->mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,YfP2 x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->P x ->P z) ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(output_body rev,e)=(o,y) ->YaW o ->P y.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDl e x z ev rec D Bx))).
assert(ObsOut:forall a,YNB ev rec a ->forall i,List.In i YQi ->Ylw(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold Ylw;cbn in I.
- left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfP2 x z ev ->memory z(ev+n2w 64)%w=memory x(ev+n2w 64)%w ->Q x ->Q z).
{ intros x z K Gas(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Gas Px)|split;[split;[exact(YfP7 x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfP8 x z ev Fr K Bf)|exact(YfP9 x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine(proj1(YAa(output_body rev)e Q T _(YoW _ _ Q T Y91 _ M 5)M YfKe _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y91 in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfPD x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfPD x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfKh _ Mark)as(i&Off& ->).
destruct(YfKq e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[| |exact(conj Px(conj Bk(conj Bf Ba)))].
2: { apply W;unfold Ylw;rewrite !Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);destruct Off as[->|[->| ->]];lia. }
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YQi)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.



Lemma Yfgu {F}(start e y:state 64 F)(rev:bool)ev rec o:
mapped start ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->
Yh4 e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaW o ->Yh4 y ev rec.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
refine(Yfgt start e y rev ev rec _ o(proj1 Ms)Root M Fr Gap
(fun x z E=>Ywj x z ev rec E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Types Here;exact(Yfgl _ e ev rec M Fr Gap site f args ltac:(destruct Types as[->| ->];reflexivity)Here).
- intros u z amount rv Hit Mu(W&L)Su Bu Au Arg Small Body.
split;[exact(proj1(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body))|].
exact(YfLH start u z ev rv Ms Hit Fr(proj1(proj1 W))L Body).
- intros x z K _(W&L);split;[exact(YfP7 x z ev rec Fr Gap K W)|].
exact(YrQ x z ev L(YfP3 x z ev 32 Fr K ltac:(lia) (YfP5 32 ltac:(cbn;auto 8)))).
Qed.

Lemma Yfgv {F}(start s t:state 64 F) (op:word 64)f body:
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord op) ->
mapped s ->evaluate(YA,s)=(None,t) ->
reached QG.entry_call start body(set_locals FEMPTY(dec_clock(Ya0 s op))).
Proof.
intros(cost&R)Fn Root Fetch M Call.
set(en:=Ya0 s op).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->
reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ intros z r Run Good.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
exact Inside. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run&_)|(exn&h&Run&_)]).
- exact(Action z _ Run Logic.I).
- exact(Action z _ Run eq_refl).
Qed.

Theorem Yfgw {F}(start s t:state 64 F)(rev:bool)ev rec:
mapped start ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w(YKQ rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yh4 s ev rec ->Yad s ev ->Y8 s ->evaluate(YA,s)=(None,t) ->
Ydy t ev.
Proof.
intros Ms Root Fetch M Fr Gap Live Buf Arena Call.
pose proof(Yfgv start s t _ _ _(output_nullary rev) (output_code rev)Root Fetch M Call)as Hit.
refine(proj2(Yfgn s t ev rec _ _ _(output_nullary rev)(output_code rev)_ Fetch M Fr Gap Live Call)).
intros o y Body Flow;exact(Yfgu start _ y rev ev rec o Ms Hit M Fr Gap Buf Arena Live Body Flow).
Qed.
End QbHT.

Module QbHU.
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
Import QbJ Qeo QbHT QJs QVd QY QT Qb3 QZ Qap QaF QbM QaU Qbq QQ QCY Qbm QbC3 Qi7 Qab QVz QJ QN QG Qba Qgn Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.


Lemma Yfgx {F}(x z:state 64 F)ev args p ls rt o:
mapped x ->YH ev ->YF x ev ->
QJ.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr V(vs&_&Found&_)Body Flow.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Found.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Found)as(amount&_&A& ->).
set(en:=set_locals ls(dec_clock x))in*.
change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YfLj en z ev amount rv M Fr V A Body);lia.
- unfold spendable,Ybi,Yj;rewrite(f_equal fst(YbNC en z tag ex(proj1 M)Body):memory z=memory en);lia.
Qed.

Lemma YML {F}(x z:state 64 F)ev:
Yj z ev 64=Yj x ev 64 ->Yj z ev 192=Yj x ev 192 ->spendable z ev=spendable x ev.
Proof. unfold spendable,Ybi;intros G B;now rewrite G,B. Qed.

Theorem Yfgy {F}(start e y:state 64 F)(rev:bool)ev rec o:
mapped start ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->
Yay e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaW o ->spendable y ev<=spendable e ev.
Proof.
intros Ms Root M Fr Gap Buf Arena Live Run Flow.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(proj2(Yfgt start e y rev ev rec(fun x=>Yay x ev rec/\spendable x ev<=spendable e ev)o
(proj1 Ms)Root M Fr Gap _ _ _ _(conj Live(N.le_refl _))Live Buf Arena Run Flow)).
- intros x z D(W&B);split;[exact(Yer x z ev rec D W)|].
unfold spendable,Ybi,Yj;rewrite(f_equal fst D:memory z=memory x);exact B.
- intros site f args Types Here x p ls rt r z At(W&B)Enter Body Good.
assert(Se:YcH f=true)by(destruct Types as[->| ->];reflexivity).
split.
+exact(proj1(Yj7(output_body rev)e x ev rec site f args M Fr Gap Se Here x p ls rt r z At(conj W(fun _ _=>eq_refl))Enter Body Good)).
+destruct Types as[->| ->].
*pose proof(proj2(YfLl(output_body rev)e ev rec(spendable x ev)M Fr site(strlit "stack_pop")args eq_refl Here x p ls rt r z At(conj(proj1 W)eq_refl)Enter Body Good))as Eq.
now rewrite Eq.
*exact(N.le_trans _ _ _(Yfgx x z ev args p ls rt r(path_mapped _ _ _ _ M At)Fr(proj1(proj1 W))Enter Body Good)B).
- intros u z amount rv Hit Mu(W&B)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|].
assert(Kept:forall i,i=64 \/i=192 ->Yj z ev i=Yj u ev i).
{ intros i I;unfold Yj;apply Hz;[rewrite Off by(destruct I;lia);lia|..];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(YML u z ev(Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
- intros x z K Gas(W&B);split;[exact(YfP7 x z ev rec Fr Gap K W)|].
assert(Bank:Yj z ev 192=Yj x ev 192).
{ apply(YfP3 x z ev 192 Fr K ltac:(lia));intros i I;cbn in I;intuition lia. }
rewrite(YML x z ev Gas Bank);exact B.
Qed.
End QbHU.

Module QMa.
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
Import Qeo QDf QbHU QY QU Qb3 Qh2 QZ Qap QbM QbCE QQ QCY Qbm Qi7 Qab Qao QJ Qbw Qag QN QG Qba Qgn Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.



Definition YhB {F}(origin x:state 64 F)ev rec:=
Yh4 x ev rec/\spendable x ev<=spendable origin ev.

Lemma YmL {F}(origin x y:state 64 F)ev rec:
Yy y=Yy x ->YhB origin x ev rec ->YhB origin y ev rec.
Proof.
intros D(W&B);split;[exact(Ywj x y ev rec D W)|].
unfold spendable,Ybi,Yj;rewrite(f_equal fst D:memory y=memory x);exact B.
Qed.

Lemma Yfgz {F} stmt(e:state 64 F)ev rec:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
forall site f args,(Yzb f=true \/f=strlit "charge_gas") ->YN site f args ->
YcE stmt e(fun x=>YhB e x ev rec)site f args.
Proof.
intros M Fr Gap site f args Types Here x p ls rt r z At(W&B)Enter Body Good.
assert(Se:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
split;[exact(Yfgl stmt e ev rec M Fr Gap site f args Se Here x p ls rt r z At W Enter Body Good)|].
destruct Types as[T| ->].
- pose proof(proj2(YfLl stmt e ev rec(spendable x ev)M Fr site f args T Here
x p ls rt r z At(conj(proj1(proj1 W))eq_refl)Enter Body Good))as Eq;now rewrite Eq.
- exact(N.le_trans _ _ _(Yfgx x z ev args p ls rt r(path_mapped _ _ _ _ M At)Fr(proj1(proj1(proj1 W)))Enter Body Good)B).
Qed.

Lemma YZu {F}(start e:state 64 F)ev rec:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->
forall u z amount rv,reached QG.entry_call start Yc9 u ->mapped u ->YhB e u ev rec ->
Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->
YhB e z ev rec.
Proof.
intros M Fr Gap u z amount rv Hit Mu((W&L) &B)Su Bu Au Arg Small Body.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact(conj Sz(YfLH start u z ev rv M Hit Fr(proj1(proj1 W))L Body))|].
assert(Kept:forall i,i=64 \/i=192 ->Yj z ev i=Yj u ev i).
{ intros i I;unfold Yj;apply Hz;[rewrite Off by(destruct I;lia);lia|..];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(destruct I;lia);lia. }
rewrite(YML u z ev(Kept 64(or_introl eq_refl))(Kept 192(or_intror eq_refl)));exact B.
Qed.
End QMa.

Module Qxf.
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
Import Q0R QMa QDf QbHU Qe2 QY Qb3 Qff Qap Qbq QQ QCY Qbm QeF QJ Qag QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YtO f:=Yzb f||bool_decide(f=strlit "charge_gas").

Theorem YC9 {F} stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function YtO fuel)stmt=true ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->Yh4 s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->
YhB s t ev rec.
Proof.
intros Static M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>YhB s x ev rec).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _;exact(YmL s x y ev rec Eq). }
refine(Yup stmt s P Transport _(YoW stmt s P Transport YtO _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live(N.le_refl _))Run Flow).
intros site f args Test Here;apply(Yfgz stmt s ev rec M Fr Gap site f args);[|exact Here].
unfold YtO in Test;apply orb_true_iff in Test as[T|T];[now left|right;now apply bool_decide_spec in T].
Qed.

Lemma YpN {F}(origin x y:state 64 F)ev rec:
YhB origin x ev rec ->Yay y ev rec ->
(forall i,i=32 \/i=64 \/i=192 ->Yj y ev i=Yj x ev i) ->
YhB origin y ev rec.
Proof.
intros((_&L) &B)W Keep;split;[exact(conj W(YrQ x y ev L(Keep 32(or_introl eq_refl))))|].
rewrite(YML x y ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact B.
Qed.

Lemma YF7 {F}(x y z:state 64 F)ev rec:
YhB x y ev rec ->YhB y z ev rec ->YhB x z ev rec.
Proof. intros(_&B)(L&C);exact(conj L(N.le_trans _ _ _ C B)). Qed.

Example selfbalance_fee_checked:Yef(effect_function YtO 2)Ytq=true.
Proof. vm_compute;reflexivity. Qed.
Example selfbalance_tail_checked:Yef(effect_function YtO 3)balance_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qxf.

Module QZq.
Import asm.
Import QaB Qae Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ Qaa QG.
Import SourceSemantics.
Import QbEq QbEs Qjl QkE QbP QqH Qke QaU Qap QdX Qn5 QdH Qfv QgL Qa8 Qan QaV Qaj Qab QY QaF Qyr.
Local Opaque evaluate guestAst Yi.

Import QjA Qiq QfM Qax Qcz Qav Q9G QbEx QajU Qpa QmG Qbo Qac Qad.
Import extra.
Import QSW QQZ Qii Qeo Q0Z Qyx Qqn QJs Qam QjR QD8 Qbg Qfv.

Import QXV QbHK QbEq Qnk Qbq QcH Qe2 QeF Qau QeI QbT Qjl Qbj.

Import QbHP QbHQ Qe8 Qpm QbM Qao.
Definition Ye8:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition YGw:=YDU(strlit "acc").
Definition copy_prefix(q:prog 64):=copy_bindings(panLang.Seq Ye8(panLang.Seq YGw q)).
Lemma Yfh0 {F}(s t:state 64 F)o:mapped s ->evaluate(YGw,s)=(Some o,t) ->Yaf(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free YeH YGw=true)by(vm_compute;reflexivity).
exact(Yjw(YGw,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.

Definition YzL {F} main(h:state 64 F)ev f:Prop:=
exists q s args p ls rt rv z,reached main h q s/\YN q f args/\
QJ.entry_call s f args p ls rt/\evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\
forall i,i=16 \/i=24 \/i=32 \/i=40 \/i=64 ->Yj z ev i=Yj s ev i.

Import QMa Qxf Qff.

Theorem Yfh1 input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yad t ev/\(Ydy h ev ->YhB h t ev rec) \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\(Ydy h ev ->YhB h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydy h ev ->YhB h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Yfgd h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done& (K&_) &Bt)|(u3&l3&c&S3&M3&Buf3&B3& (K3&_) &A3&C3&R3&F3)].
{ left;split;[exact Done|split;[exact Bt|]];intro Al;exact(YpN h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K). }
assert(G3:Ydy h ev ->YhB h u3 ev rec)
by(intro Al;exact(YpN h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yef(effect_function YtO 2)Ye8=true)by(vm_compute;reflexivity).
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ change(Yad(Yl t)ev);rewrite F3.
exact(proj2(Ysl Ye8 u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
intro Al;apply(YmL h l3 t ev rec(f_equal(@Yy _)F3)).
exact(YF7 h u3 l3 ev rec(G3 Al)(YC9 Ye8 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Ye8 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysl Ye8 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YpN h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YF7 h u3 u4 ev rec(G3 Al)(YC9 Ye8 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.

Definition YzO:prog 64:=
(panLang.Seq
(panLang.If(Cmp NotEqual(panLang.Var Local(strlit "n")) (panLang.Const(n2w 0)))
(panLang.DecCall(strlit "ms")One(strlit "sat_word") [(panLang.Var Local(strlit "mstart"))]
(panLang.DecCall(strlit "cs")One(strlit "sat_word") [(panLang.Var Local(strlit "cstart"))]
(panLang.Call(Some(None, (None))) (strlit "buffer_read") [(RField 0(panLang.Var Local(strlit "code"))); (RField 1(panLang.Var Local(strlit "code"))); (panLang.Var Local(strlit "cs")); (panLang.Var Local(strlit "n")); (Op asm.Add[(panLang.Load One(Op asm.Add[(panLang.Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (panLang.Var Local(strlit "ms"))])])))
panLang.Skip)
(panLang.Seq
(panLang.Call(Some(None, (None))) (strlit "pc_add") [(panLang.Const(n2w 1))])
(panLang.Return(panLang.Const(n2w 0))))).
Definition YxD:prog 64:=
panLang.Seq(panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1(panLang.Var Local(strlit "x"))])
(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]YzO).
Lemma Yfh2:Yh guestFn_op_extcodecopy=copy_prefix YxD.
Proof. reflexivity. Qed.
End QZq.

Module QbHV.
Import asm.
Import QaB Qae Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ Qaa QG.
Import SourceSemantics.
Import QbEq QbEs Qjl QkE QbP QqH Qke QaU Qap QdX Qn5 QdH Qfv QgL Qa8 Qan QaV Qaj Qab QY QaF Qyr.
Local Opaque evaluate guestAst Yi.

Import QjA Qiq QfM Qax Qcz Qav Q9G QbEx QajU Qpa QmG Qbo Qac Qad.
Import extra.
Import QSW QQZ Qii Qeo Q0Z Qyx Qqn QJs Qam QjR QD8 Qbg Qfv.

Import QXV QbHK QbEq Qnk Qbq QcH Qe2 QeF Qau QeI QbT Qjl Qbj.

Import QbM Qi7 Qx6 Qh2 Qfb QgA QdB Qlc Qao Qbw.
Lemma Y4P {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args Yc9 ls rt ->
evaluate(Yc9,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\
Yad t ev/\Y8 t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(YfQh start x site root stack ev rec tail l bs tx msg fence first Cs Root M N
site args(conj eq_refl eq_refl)x Yc9 ls rt _ t(reached_root _ _)
(conj(conj Xx Res)(conj Bf Ba))Enter Body Logic.I)as((Xt&Rt) &Bt&At).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
split;[|exact(conj Bt At)].
split;[exact N|split;[split;[exact Xt|split;[exact Rt|]]|]].
- intros addr A;rewrite(Hz addr);[exact(Ox addr A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcD x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[split;[exact(proj1 Sz)|]|exact(YRY x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(YyL x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yj;apply Hz;
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbHV.

Module QbHW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj.

Import Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait Qar.
Import Base.
Import words alignment.
Import panSem.
Import QaA Qbd QcF Qbs Qbj QaI Qaq Qas QaQ Qad Qbt QaW Qae.
Import SourceSemantics Parameters.
Import Qcw Qcv Qah Qau Qan Qaj Qdy QaM Qais QfQ QQ QcB Qai Qaf Qao QJ Qcq QMI QaI QN QdF QG Qad Qgm Qkc Qf7 Qae Qgg Qaq.
Import SourceSemantics.
Import QQl Qcw Qj0 QcB Qdv Qjb Qnd Qh8 QVR QcF Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA QcW Qaq QaI Qfi QlS Qbp.
Import Ast HostMemory.
Import Qb1z QaB QT QU Qau Qan Qaj Qu4 QQ Qab QbL Qgr Qac Qag QJ Qfd QgB Qaa Qbj QaI QN QdF Qqd QG Qad Qbp Qae Qam.
Import asm.
Import Qat QaE QpC Qgl Qak Qa1 QhR Qc0 Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qaa Qav QcA QgM Qaj Qgp QiT QbF QnE QG QbI QCg Qqa QtD QEr QDF QCq.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QCD QDB QdH QiU QDw Qah ProtectedGlobal.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qbw QDq QRZ QS6 QeP QcN QbG QbZ QaF Qadb Qb9 QUT Qfi Qbb QpK Qadc QjI QHk QzW Qacx Qte Qacy QfB QuD.


Import Qbd QY QZ QaH Qaw Qas Qad QaW Qcp QSK QaB QT QU QQ QnT Qab QJ Qac QN QaQ Qae Qno Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qb1 Qgm QcF QiM QgD Qbt.

Import Qaam Qacu Qbz Qail Qoh Qaid Qaih QPZ QaA Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw Qaij Qaic Qaib QCJ.
Import Parameters SourceSemantics.
Import QN QT QaR QlS QP1 QoA Qbb QaA QaW Qbd Qmy QZ QaH QY QaI Qas Qa5 QaQ Qaq Qad Qae Qio QiH Qaib Qaid Qaic Qaih Qcp QO4 Qail QM8 Q25 Q9Q Qaij Qaii QmS Qb9F Qb9G QSK Qg6 QUm QsN QWF Qgr Qbj Qbp QPD Q47 QR1.
Import extra.
Import Qag QcD QaP QaO QbJ QaG QZ QgT Qfl QdT Qdd QaK Qbi QcU Qlf QbO QgV Qai QbH QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM QlE Qih Qjn Qdp Qgf QiO QhN QfK QfB Qmj QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ Qak Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qa9 Qan Qab Qdi Qdm QaVe QdJ QaY8 QqF Qq2 QpH QwX Qxt Qjb QcB QaY9 Qh8.


Import QQl QMI QajB Qb9H QVn QwZ Q47 QR1 QsN QPD Qbj Qbp QUm QWF.

Import QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix Qb9I Qb9E Qb9J Qnw QZA QN QT Qae Qad Qbf QBb QsS Qfo Qam Qxo QzF Qc5 QbL QaB QaS Qah QHj Q2Q Q1w Qfg Qdo Qvp Qaf QG Qau QQ QacR Qbw QJ QaN QaD Qaw Qac QU Qb9L Qb9K QOh QgB Qqd QOd QbT.
Import option.

Import Qa3 ProtectedGlobal Qdk QaL Qag QaE.
Import Qyp Qaj8 QJ8 Qae Qaw QN QU QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW Qip Qay QeJ QdU Qhu Qm3 QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qa1 Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qbl QjX QmN QG Qaj Qau.


Import QfQ QfM Qsh Qbv.
Import QbX Qaf Qbu ProtectedGlobal.
Import Qah Qcv Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa QvE QMm QiO Qft QyH QqZ Qql Qan Qj2 QcT QFN Qam Qcb Ql3 QcY QfO Qey Qgc QdR Qow QcG Qdx QiY Qgi QdU Qdt Qaw QfG QgM QaP Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qad QaCn Qae QeX Qlw Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import Qb9s Qb9v Q68 Q1A QbA6 Qib.



Import Qi3 Qjq QaL QkF QcW.


Import Qhz Qa8 QhL QeY Qlu QkW QiV.

Import QdH QQC QSo.

Import QUU QU7 QVb Qi8.

Import Qkf Qeo QxW QV9 QVu QIu QpC QPs QI8.

Import Qmw Qae6 QSp QSy Qkr Qad4 QGi QkD QpU.




Import Qbp.




Import QJa QJe QII QK3 QqB QKy QlJ.



Import QXS Q0Q Q1a Qaqc Qaqd QVx Qbd QaW QaA Qbb QaI Qd5 Qbj QR3.

Import QbCw Qiw QbD7 QbCy QCd QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 QlH QUX QbDA Qu1 QbDF QbDJ QbDL Q0y Qx7.

Import QbDK QFZ Qa62 QbDI QqM Q0Z.


Import Qon QhY Qkd Qx6 QhP Qh2 QDW QbDM.

Import Qn5 Qlc QbDN Qjs QbDO Qpm QDx QbA9 Q5f QdL.

Import QGQ Qnr Qzm Qrb QwR QwY QnO QbZ QHS QNm QA5 QJp QkA QcO Qa4 QHT QO6 QN4 Qym QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qd3.


Import QjZ Qkm Qaq QbB Qai.

Import QbDQ QaiI QBc QdX Qfv Qb3z QdB QbDC QbDS QiU QbDT Qxm QjU Q48 Qjt QbDV Qj4 QqG QBp Qkl Qk4.


Import QbEQ QbEP QAM QdQ Qat QaE Qcm Q3k Qc4 Qpd Qb8 QIg QUL QYE QJN QAt QxX QSN.

Import QnH QbDa Q4m QaR QmS Q5m QTS QbDb QSk Qaz QTL QCi Qcz Qnz QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 QMT QoU QO1 QadS QiP QsJ QDa QEk QGK Qad QbBO QoN QoA Qsk QU8.

Import QFh Qcy Qh9 QAC QN6 Qmi QW4 Qgy QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QdG QbAw QbAv.

Import QlL QMS QuA Qnc Qda QAf QoQ QiT Qgp Qkg Qqi QaO QBk Qj7.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import Qq7 Qa1 MessageFields.

Import QbT QaM Qy3 QfN QkN QbDX QRN.

Import QN2 QzA QWH Qyy QAw QVT QRq QdM QaH QaS Qae QbP QbEM QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1 Qk5 Qet.

Import Qzg QjE QaN Qog Qay Qe8 Qel QaKt Q2y Qa7b.


Import QRT QqE Qwe Qa9c QC2 QlW Qch QjP QxQ Qbr QbEO Q7S QQ1 QcK QaB Qbi Qbh.


Import Qvg QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu QbI QEW QOa Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 QNZ Qps Qjo QhB Qac.

Import QaU Qah Qrg QbX Qkn Qa9S QnV Qbm QaJ Qa9T.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y QiN QbU QpO Qjv QLD Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7 Qa3 QQu Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O QbES QT3 QJd QbET QVy QbEU QXU QbEV QbEW Qke Qyx Qfb QwG QqH Qg7 QQ4 Qcq QFs.

Import Qwk QadF Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QLg QeF Qe2 QbCV Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QY Qe3 QdQ Qr6 Qb7 QaL Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ QnO QGe Qac QaB Qay Qam Qnr QaJ QeF Qab Qps QaX Qjo QaD QIC Qag Qbm Qeo QIK QoR QIf Qrb Qwb Qtn Qcg Qk3 Qck QaT QcP QbH QbB Qr7 Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QbBs QbC6.
Import Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU QdX QhP QqB QbM QdH QaF QQ Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m Qi7.
Import list.
Import QbCr QqB QbCs QbCt QbCu QTj Qgy Qd3 QUy Qb3 Qbw QAt Qcu QeN QaR Qet QbP Qfb QDa QiP QsJ QGK QwG QPM QoN QfN QN2 Qk2 QqA QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qe5.

Import QjK QpO.

Import QhR Qim Qav Qhq Qig QaP QfU.

Import QcZ QX0 Qk4 QQt QFo Qgp QaD Q1G Qnc QTJ.

Import Q3j QaS QT QN QU QY Q0P Qaw QTe QQk Q2W QaG QaK Qnu Qak QQ Qa6 Qap QZ.
Import QOF Q3G Q2a QbF QbK QbZ QYn QX3 Qda ProtectedGlobal Qa3 Qac.
Import QJA QKS Qyy QYO QAw.
Import ffi.
Import QBu Qwr QxS QGE Qvf Qep Qfa Qta QBW QBX QFt QGd QjQ Qye QiN QF9 QFR Qgn Qi8 QbY QGx QIs QzB QqN.



Import QqR QcP QDY QnV Q0s Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLI Qf0 Qb9y QYC Qy0 QbK Qgh QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe Qb9h QbA2.

Import Q2f QgO QiX.


Import Qn6 Qd5 QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS QoA.


Import Qmi Qsk QbAB Qf4 Qxi QkT Qu1 QbAO QbAN QbA6 QOK QwI QeX Qmk QgT Qgv Qn8 QiZ Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI Qoe.

Import Qxy QaCj Qlt Qec Q5s QRq Q58 Q5e QaBh QaO QSs QFs Qyy QR4 QRt QSd QvH QSe Qys QLq Qgf Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QeT QWm QWb QoX QfB QpK QW9 QV3 QW0 Ql2 QabT QfK QXI Q3h QUT QabZ Qabd Qaba Qib Qdo QbEV QbEW QdL QI8 QIu Qbc Qacq QadB QadC QadD QUx QaAD Q6j Qaqx QtM Qqx Qj8 QgA QXx QbBw QbBb Q7F Qrs QaMi.

Import QbDa QbCU Q4m QgF QkM QbCO Qd3 QUy QDS QwH QbP QIi QuC Qxa QdE QhQ QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qb4A QPb QPM QoN QN2 QGK Qkm QVx QiD Q1X Qb7X QbEu QQT.

Import QjH Qmp QMH QPY Q1W QvI QacJ QaZX Q8M Qde Qcn QaEy Qfc Qiw QLE QTJ Qjt QjU QaqR Qd9 QU6 QVF QkS.

Import Qiy Ql9 Qce Qb7 QdO Qro QKL QL9 Qk1 QN6 Qqm Qcz Quj Qda QcO Qg7 QgN QgH Qd4 QPK QnO Qgy Qt7 QI2 QlL QwJ QdP Q1l Qjy QmD QNg QbEw QbBO QfN QsJ QbDT QRN QiP QwM Qdk Qnc QdK QaqS Qj4 QdG QU8 QwG Qet Qb3 Qcy Qh9 QkA QFh QWI QeN Qzg Q2G QIl QPZ QaV Qgo QfD Qg5 QgX Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qf2.
Import QfC Qam Qa1 QbC Qdb Qfs Qf1 Qdi QeB Qbx QaY QbN Qab QcT Qey Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qc8 Qfz Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ Qb2 QfZ Qb1 Qgm Qkc QfQ Qcs Qcv Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qx1 QgG QcW QSJ Q7m Q5P Qf8 QYN QiW Q7J Q8k QwC QYU Q6i Q7K Qun QXy QwP QWF QUm Q8N Q8Y Q9c QpC Qgl QhR Qc0 Qba QwW QBz Qmd QiG Qa0 Qog QqM Ql5 Qkl QnE Qq7 QcD QBN Qk4 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QcA QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq Qa3 QoQ Qkg Qbh QCD QDB QiU QDw Qfi QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk QBp QkG QGT QjE.

Import QYd Qadq QBJ QajI QajN QajR Q8Z.


Import Q8D.

Import Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU QEN QadY Qbg Qadl.

Import QEs QFc Qhz Q2H Qbf Q5l Qadp QXn QLf Q8j QajX Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA QaL Qb4 QaX Qrb Qa4 Qbe QbF2 Qk3 QbGi QbEP QbGj Qaf Qaa QbGk QbGn QQH QAh Qf5 QbGo QbGp QbGg QoU QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qjv QkN QbH3 QbH4.

Import QbH5 QbH6 Qps Qcm Qjo QbHI.

Import QbEt QbEv QU QaZ Qaw Qig QbD QdU Qdt QcK Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll QFo QvU.


Import Qdy Qr4 QjW QV7 QeZ Qbd QY QjI QM8 Qg6 Qac Qb9 QbQ Qad Qbt QaW Qcp QbEX QPD Qxe QbJ Qfd Qad5 Qgw Qsg QD8.

Import Qaj QG Qiu QVw Qdh QbEr Qbn Qa6 Qan Qai QbH Qav QakH Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi QN Qk5 QJ Qa7 Qbi.

Import QD5 QQ1 QT3 QJd QXU QbEU QCd QbEs Q0R Qke QbB QDx Qpm QRR QGt Q2u Q2I Qae QVk Qid Q8H Qi2 QIK QIf Qb9a QO5 Qqj QakQ QoR Qwb Qpd Qfb QzR Qnw QR1 QDq QRZ QS6 QeP QaQ QcN Qas QbG QbZ QaF QgB QaH Qak QadZ QDr Qadj Qadk Qada Q9G QbM Qd8 QOs QO4 Qaz QG8 QajT QgD.

Import QSK QWc QkE QGL QSW QWE QdX Qn5 QQZ Qqn Qmc QhE Qb8 Qbo QcH Qe8 Qkw Qwe Qnk QjR QhY Qyx Qyr Qcg Qgr QaiZ.

Import Q7w Q25 Qaia Qbs Qaan QaA QMI Qr2 Qaiv.

Import Q8I Q7L Qaix Qaj1 Qaj4 QOd Qjl QbT Qeb QMe Qbp Qaiw QcE Qjp QdJ Qdm Qbk QaT QeL QbE QaB QayT Q8O Qawt QT7 Qmz QaJ Qx8 QcQ Qca QjA QbHL QbHM QbHN QbHJ QVB QmG QajU QcF QTL QaR QbBo Qaq Q5m QhP Ql4 Qo2 Qay QaU Qbq Qag QP7 QbCm QbCn QbCD QbCo QbCA QnA QbCg QiR QbC3 QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH Qx6 QUX QDe QiM Qoh Qbb Qcl QeI Q1c QaI Qfv QgL QajE Qbz Qajo QacB QakG QdH Qbj QdB.

Import QVE QqH Qng Qnz Qi7 Qlc.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Theorem Yfh3 {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N(Lx&Cx&Ox)Gl D B Low High.
pose proof Cx as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Lim&BsF&TxF&Fe0&Mg&Fi&Bs&Ts&Bl&Tx&Wa&Gr&Un&Bd).
change(w2n Yz)with scratchStart in Lim.
assert(Track:forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob(Cw1&Cw2);apply Low;destruct(Bd b len Ob)as(_&_&E);lia. }
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->YH p/\w2n rec<=w2n r0/\YBF s p r0).
{ intros p r0[E|I].
- injection E as<- <-;exact(conj Fe(conj(N.le_refl _)(YeK s ev rec Act))).
- destruct(Ylv _ _ _ _ _ N p r0 I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(YeK s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,Yj s p 136=panSem.Word tab ->
w2n rec<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite Tb in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&O5);lia. }
destruct(YQL s ev rec tail Px)as(hp0&Hp0).
assert(E0:hp0=hp)by(unfold Yo in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as ->;reflexivity).
subst hp0.
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(YfZx s t root stack ev rec tail l rec N D Gk);[|exact(N.le_refl _)|exact High| | |exact Lx].
+intros low(h1&H1&L1);exists h1;split;[unfold Yo in*;now rewrite Gl|lia].
+intros a A;destruct(YyB s ev rec hp a(YeK s ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*apply Low;lia.
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo' &Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob&_);exact(Track b len a Ob Cw).
- split.
+apply(YfYN s t root stack ev rec tail bs tx msg fence first N Px Gl D B Low);[|exact Cx].
intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp&Sr&_);destruct(Hdr p r0 I tab Tb)as(Ht&Hp2).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
split;[apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply High;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yq by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End QbHW.

Module Q8s.
Import asm.
Import QaB Qae Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qag QQ Qaa QG.
Import SourceSemantics.
Import QbEq QbEs Qjl QkE QbP QqH Qke QaU Qap QdX Qn5 QdH Qfv QgL Qa8 Qan QaV Qaj Qab QY QaF Qyr.
Local Opaque evaluate guestAst Yi.

Import QjA Qiq QfM Qax Qcz Qav Q9G QbEx QajU Qpa QmG Qbo Qac Qad.
Import extra.
Import QSW QQZ Qii Qeo Q0Z Qyx Qqn QJs Qam QjR QD8 Qbg Qfv.

Import QXV QbHK QbEq Qnk Qbq QcH Qe2 QeF Qau QeI QbT Qjl Qbj.

Import QbHP QbHQ Qe8 Qpm QbM QZq QbHV QbHO Qh2 Qd8 Qbz Qng QbCr QbHW Qao Qbw Qlc QdB Qo2.
Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Yaa(memory x)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Yaa(memory x)ev 24)+w2n(Yaa(memory x)ev 32).

Import Q1K QMa Qxf.
Lemma Yfh4 {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
panSem.code x=Yi ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\meter_cells x z ev.
Proof.
intros Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPV x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfPp x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(YeV x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|intros i I;apply High].
pose proof Fr as(_&TopBound&_);change(w2n ev+280<=2965299200)in TopBound.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(Yfh3 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YRY x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Definition copy_guard:=match YzO with panLang.Seq p _=>p|_=>panLang.Skip end.
Definition copy_pc:=match YzO with panLang.Seq _ p=>p|_=>panLang.Skip end.

Lemma Yfh5 {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:
mapped x ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\(YhB h x ev rec ->YhB h z ev rec).
Proof.
intros M B Buf Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\(YhB h x ev rec ->YhB h u ev rec)).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y4z h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yen s t ev E Fp)(fun A=>YmL h s t ev rec E(G A)))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yfh4 u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy(fun A=>YpN h u y ev rec(K A) (proj1(proj1(proj1(proj2 By))))Cells))). }
pose proof(Yup copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf(fun A=>A)))E Lf)as(I&Bz&K);exact(conj I(conj Bz K)).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf(fun A=>A)))E Logic.I)as(I&By&K).
split.
+exact(YO1 h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r
ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ M S)I R Lf).
+split.
{ destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
exact(proj2(Ysl copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S)Fr(conj(proj1(proj1(proj2(proj2 I))))By)R Lf)). }
intro A;destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
exact(YF7 h y z ev rec(K A)(YC9 copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S)Fr Gap(proj1(K A))R Lf)).
Qed.
End Q8s.

Module QbHX.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVG Qaqe Qarm Qck Qax Qaxn QaN QJ Qaf QaT Qao Qam Qac QT QN QU QbD QRY Qaum QaP Qbl Qbx.

Local Opaque evaluate Yi.
Definition YxR:=Yh guestFn_ws_get_storage.
Definition Yfh6(p:prog 64):bool:=
match p with
|Dec tab One(panLang.Load One(Op Add[Var Global ws;Const off]))(DecCall result(Comb[One;One])f _ _)=>
bool_decide(tab=strlit "t" /\ws=strlit "ws" /\off=n2w 32/\result=strlit "m" /\f=strlit "htab_get")
|_=>false end.
Definition Yfh7 f:=bool_decide(f=strlit "ws_storage_trie").
Definition Yfh8(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>Yfh7 f|_=>false end.
Definition Yfh9:prog 64:=
match YxR with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YfhA:prog 64:=
match YxR with DecCall _ _ _ _ q=>q|_=>Skip end.

Definition YfhB:prog 64:=
match YfhA with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YfhC:prog 64:=
match YfhB with Seq g _=>g|_=>Skip end.
Definition YfhD(p:prog 64):bool:=
match p with Seq _ q=>Yfh8 q|_=>false end.
Local Example storage_cache_gate_shape:YfhB=Seq YfhC Yfh9.
Proof. reflexivity. Qed.
Local Example root_reader_shape:YxR=
DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]YfhA.
Proof. reflexivity. Qed.
Local Example incoming_witness_cache:
forallb(YqF Yfh6 Yfh7)(functions guestAst)=true/\
forallb(YaG(YhU Yfh6(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU Yfh6(fun _=>false))(fun _=>true)YxR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_call_sites:
YeZ Yfh8 YxR=[Yfh9;Yfh9].
Proof. vm_compute;reflexivity. Qed.
Definition YfhE f:=existsb(fun k=>bool_decide(f=k))Ye1X&&
negb(bool_decide(f=strlit "ws_get_storage")).
Local Example storage_cache_root_prefix:
forallb(YaG Yfh8 YfhE)(functions guestAst)=true/\
forallb(YaG YfhD YfhE)(functions guestAst)=true/\
excludes_before_gate YfhD Yfh8 YfhE YxR=true/\
checked_marked_prefix YfhD YfhE YxR=true/\
excludes_site Yfh8 YfhE YfhC=true/\
QaP.framed(strlit "root")YfhC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_gate_sites:
YeZ YfhD YxR=[YfhB;YfhB].
Proof. vm_compute;reflexivity. Qed.

Local Lemma YfhF {F}(s t:state 64 F):
forallb(YaG Yfh8 YfhE)(functions guestAst)=true ->
code s=Yi ->reached Yfh9 s Yfh9 t ->t=s.
Proof.
intros Closed C At.
destruct(Ya2 _ _ _ _ At)as[(_& <-)|(body&en&Step&Rest)];[reflexivity|].
exfalso.
pose proof(Yfb _ _ _ _ C Step)as Ce.
assert(Safe:excludes_site Yfh8 YfhE body=true).
{ unfold Yfh9,YxR in Step.
cbn[Yh guestFn_ws_get_storage panLang.body]in Step.
inversion Step;subst;[|reflexivity].
eapply Yeq;[exact Closed|exact C|eassumption|reflexivity]. }
pose proof(YaT _ _ Closed _ _ _ _ Ce Safe Rest)as No.
change(true=false)in No;discriminate.
Qed.
Local Transparent Yi.
Local Example root_reader_lookup:FLOOKUP Yi(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(YckL,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Local Lemma YfhG {F} mark target(u s:state 64 F)k sh f args tail:
mark(DecCall k sh f args tail)=false ->
caller_path mark target u(DecCall k sh f args tail)s ->
exists p ls rt rv done,
entry_call s f args p ls rt/\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),done) /\
shape_of rv=sh/\caller_path mark target u tail(set_var k rv(set_locals(locals s)done)).
Proof.
intros Off Path;inversion Path;subst;[congruence|].
do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|eassumption]]].
Qed.

Local Lemma YfhH(root:word 64):
lookup_code Yi(strlit "ws_storage_trie")[ValWord root]=
Some(YvM,(FEMPTY|+ (strlit "root",ValWord root),One)).
Proof.
unfold lookup_code;rewrite cache_decl.
match goal with|- (if ?test then _ else _)=_=>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.

Theorem YfhI {F}(s cache:state 64 F):
code s=Yi ->
reached YxR s YvM cache ->
exists(entry done:state 64 F)root,
Yl entry=Yl s/\
evaluate(YckL,entry)=(Some(panSem.Return(ValWord root)),done) /\
Ya cache(strlit "root")root.
Proof.
intros C E;destruct incoming_witness_cache as(D&Parents&Root).
destruct(Yf8 Yfh6(fun _=>false)Yfh7 D Parents YxR s cache YvM
C Root eq_refl E eq_refl)
as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&Args&Lookup&_) & ->)]);[discriminate|].
assert(Mark:Yfh8 site=true)
by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];exact Name).
pose proof(Yc5 _ _ _ _ _ C Site Mark)as Member.
rewrite storage_cache_call_sites in Member.
assert(SiteEq:site=Yfh9)by(destruct Member as[<-|[<-|[]]];reflexivity).
subst site.
destruct storage_cache_root_prefix as(Closed&Gates&Before&Prefix&Guard&Slots).
destruct(YeFG YfhD Yfh8 YfhE
Closed YxR s Yfh9 caller C Before Site Mark)
as(gate&midpoint&Marked&At&GatePath).
pose proof(Yc5 _ _ _ _ _ C At Marked)as InGate.
rewrite storage_cache_gate_sites in InGate.
assert(G:gate=YfhB)by(destruct InGate as[<-|[<-|[]]];reflexivity).
subst gate.
pose proof(YeOI _ _ Gates _ s _ midpoint Prefix C At Marked)as Path.
rewrite root_reader_shape in Path.
destruct(YfhG _ _ _ _ _ _ _ _ _ eq_refl Path)
as(body&root_locals&rshape&val&done& (avs&_&L&_) &Run&Typed&Tail).
pose proof(Yai _ _ _ _ _ _ _ _ _ C root_reader_lookup L)as ->.
destruct(Ye9 val Typed)as(root& ->).
pose proof(Yxv _ _ _ _ _(strlit "root")Tail eq_refl)as Saved.
assert(Keep:Ya midpoint(strlit "root")root)
by(unfold Ya;rewrite Saved;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MidCode:code midpoint=Yi)by exact(YP _ _ C _ _ At).
rewrite storage_cache_gate_shape in GatePath.
destruct(Ya2 _ _ _ _ GatePath)as[(Eq&_)|(q&en&Step&Rest)];[discriminate Eq|].
pose proof(Yfb _ _ _ _ MidCode Step)as EnCode.
inversion Step;subst.
- pose proof(YaT _ _ Closed _ _ _ _ MidCode Guard Rest)as No.
change(true=false)in No;discriminate.
- pose proof(YfhF _ _ Closed EnCode Rest)as Same;subst en.
lazymatch goal with E:evaluate(YfhC,midpoint)=(None,caller) |- _=>
pose proof(Ybk(strlit "root")YfhC Slots midpoint caller None E Logic.I)as Fin end.
assert(Arg:Ya caller(strlit "root")root)by(unfold Ya;now rewrite Fin).
change(strlit "ws_storage_trie"=fn/\[Var Local(strlit "root")]=args)in Here.
destruct Here as[<- <-].
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
rewrite(YP _ _ C _ _ Site),YfhH in Lookup.
pose proof(f_equal(fun x=>
match x with Some(_,(fields,_))=>FLOOKUP fields(strlit "root")|None=>None end)Lookup)as Key.
change(Some(ValWord root)=FLOOKUP ls(strlit "root"))in Key.
exists(set_locals root_locals(dec_clock s)),done,root.
exact(conj eq_refl(conj Run(eq_sym Key))).
Qed.
End QbHX.

Module QbHY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbK QT QU QQ4 Qdo QQ Qaw QJ8 QN QaZ Qay QiS.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Lemma YfhJ {F}(s t:state 64 F)sp v:
mapped s ->YlB sp(globals s) ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
YlB sp(globals t).
Proof.
intros M Ptr E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L Ptr Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(Yadg _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct(YbC _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(Ydq _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbC _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YQ _ _ _ _ Run M))in Look.
destruct(YaCu _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YK1 in Finish;subst endst.

change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Definition storage_seed f:=bool_decide(f=strlit "_decode_witness_node") ||Yddx f||Yddt f.
Lemma YfhK {F} sp:@Yso(YlB sp)F storage_seed.
Proof.
intros f Q;unfold storage_seed in Q;apply orb_true_iff in Q as[Q|Q];[|exact(Yddu sp f Q)].
apply orb_true_iff in Q as[Q|Q];[|exact(Yddy sp f Q)].
apply bool_decide_spec in Q;subst f;intros vs pc ls sh L s t v M S E.
assert(Fn:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YfhJ(set_locals ls s)t sp v M S E).
Qed.

Definition YfhL:=List.map strlit["ws_get_account_optional";"ws_storage_root_of";"decode_witness_to_mpt";"ws_storage_trie";"bswap64";"u256_from_be";"ws_get_storage";"stor_lookup"].
Definition YfhM:=Eval vm_compute in fold_left Yqa YfhL storage_seed.
Example storage_check:arena_check YfhM(Yh guestFn_get_storage)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfhN {F}(s t:state 64 F)sp v:
mapped s ->YlB sp(globals s) ->evaluate(Yh guestFn_get_storage,s)=(Some(panSem.Return v),t) ->YlB sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yoz Yqa(@Yso(YlB sp)F) (@YCx(YlB sp)(YTK sp)F)YfhL storage_seed(YfhK sp))as Env.
exact(YpB _(YTK sp)_ Env _ storage_check s t _ M Sp Run Logic.I).
Qed.
End QbHY.

Module QbHZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qbg QbEi Qbd QY QT QBn QU Qhw FirstDirectRows Qb98 Qzu Qvz QZ Qh3 QQ Qa8 Qab QjV QiA Qao QJ Qag QlS QzR Qoh Qjh Qbj QaI QN Qaq Qas Qnw QvN Qa2 Qaz Qby QaQ Qad Qfu Qbt Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Definition YfhO {F}(s:state 64 F):=
exists hp bs q,Yo s hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
Yj s bs 72=Word(Yx q) /\table_stride q=24/\Ybe s hp q.

Lemma YfhP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yj s tx 24=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YfhO t.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)
Slot M T K V Run.
destruct(Ybl _ _ _ _ YaF Bl ltac:(apply in_or_app;right;now left))
as(xs&q&ys&Eq& (_&Field) &_&Str).
destruct(Ybl _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))
as(us&r&vs&Er& (_&Cell) &_).
change(Yj s tx 24=Word(Yx r))in Cell;rewrite Cell in Slot;injection Slot as<-.
change(Yj s bs 72=Word(Yx q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yx r<>Yx q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite<-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready&Apart).
destruct(Items q Q)as((Low&Width&Wide&Rep) &_).
destruct(YoS s t hp ret M H Al Lim Run)as(Keys&stop&P&_&Grow&Cap).
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl:List.In(strlit "bs")YwR));exact Bs|].
pose proof(Ykj s t hp r key value ret Ready H Lim M T K V Run)as Keep.
split.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80)
by(left;left;left;auto).
destruct(Bounds _ _ Own)as(A&B&C).
unfold Yj in*;rewrite(Keep bs 80 _ A B C(proj1(Yfg _ _)Apart bs 80 Own));[exact Field|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split;[exact Low|split;[exact Width|split;[exact Wide|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yly s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(YcA s hp _ _ _ _ Rep Low Wide base len Seg)as(L&Len&Top).
exact(Keep base len cell L Len Top(proj1(Yfg _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.

Local Example mark_shapes:sget(QiA.params(strlit "htab_set"))(strlit "key")=Some One/\
sget(QiA.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.

Lemma YfhQ {F}(s t:state 64 F):
YfhO s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YfhO t.
Proof.
intros(hp&bs&q&H&L&B&G&Str&Low&Width&Wide&Rep)Mem Gl D End.
exists hp,bs,q;unfold Yo,Yj in*;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Yly s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.

Lemma YfhR {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped x ->Yam x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yf5N,x)=(None,z) ->YfhO z.
Proof.
intros M R Run.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(call_none _ _ x z Run)as(b&ls&rt&v&y&En&Body& ->).
destruct(YeXn x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qvz.YeYw)as ->.
pose proof(QvN.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
refine(YfhQ y(set_locals(locals x)y) (YfhP(set_locals ls(dec_clock x))y bs pl rows n bo arr tx log builder msg fence first tab key value v
R' Slot M T K V Body)eq_refl eq_refl eq_refl eq_refl).
Qed.

Lemma YfhS {F}(x z:state 64 F)v:
mapped x ->YfhO x ->
evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->
forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M(hp&bs&q&H&L&Bs&Cell&Str&Ready)Run.
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
rewrite(proj1(YeYx _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b&ls&rt&rv&y&En&Body& ->).
destruct(YeXn x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab&T&Slot).
rewrite Cell in Slot;injection Slot as<-.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qvz.YeYw)as ->.
pose proof(QvN.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct Ready as(Low&Width&Wide&Rep).
assert(R:Ybe(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Yly x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(YK2(set_locals ls(dec_clock x))y hp q key value rv R H L M T K V Body).
Qed.

Lemma YfhT {F}(x y:state 64 F)p:
code x=Yi ->YfhO x ->Ylx(arithmetic_reader 8)p=true ->
evaluate(p,x)=(None,y) ->code y=Yi/\YfhO y.
Proof.
intros C Ready Check Run.
pose proof(Yf5 _(YbQ 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(YfhQ x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma YfhU {F}(x y:state 64 F)dst args:
code x=Yi ->YfhO x ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->
code y=Yi/\YfhO y.
Proof.
intros C Ready Run.
destruct(Yq6 _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&A&L&E& ->).
rewrite C in L.
pose proof(YbQ 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L
(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(YfhQ x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma YfhV {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first p args:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
lreach Yfv s p y ->YN p(strlit "record_pre_state_read")args ->
YfhO y.
Proof.
intros M R Sk Order L Here.
cbn[Yfv Yh guestFn_get_storage body]in L.
apply YgU in L;destruct L as[[E0 _]|(b&ls&rt&v&z&En&Body&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YDP)as ->.
pose proof(YhH s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YHm(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v
(proj1 M)Sk Order Rc Body)as Rz.
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in L.
pose proof(YhH z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YQ _ _ _ _ Body M).
apply YeD in L;destruct L as[[E0 _]|[L|(u&Mark&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YmZ;[|exact L|exact Here];vm_compute;reflexivity. }
pose proof(YfhR x u bs pl rows n bo arr tx log builder msg fence first Mx Rx Mark)as U.
pose proof(proj1(YQ _ _ _ _ Mark Mx))as Cu.
apply YgU in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Body2&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me&Gl&D&B&C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(YfhQ u x2 U Me Gl D B)as U2.
change(code x2=Yi)in C.
do 3(apply YeD in L;destruct L as[[E0 _]|[L|(next&Run&L)]];
[rewrite E0 in Here;contradiction|exfalso;eapply YmZ;[|exact L|exact Here];vm_compute;reflexivity|
match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(YfhU _ _ _ _ C U2 Run)as(C' &U') |evaluate(?prog,_)=_=>destruct(YfhT _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' &U')end;
clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(YeXp _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> &_).
exact U2.
Qed.

Definition YfhW {F}(s:state 64 F)(floor:N):=
forall site x args b ls rt z v,
lreach Yfv s site x ->YN site(strlit "ws_get_storage")args ->
QJ.entry_call x(strlit "ws_get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall a,floor<=w2n a ->memory z a=memory x a.

Theorem YfhX {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
scratchStart<=floor ->YfhW s floor ->storage_read_frames s floor.
Proof.
intros M R Sk Order Low World site x f args b ls rt z v L Here[->| ->]En Body.
- pose proof(YfhV s x bs pl rows n bo arr tx log builder msg fence first site args M R Sk Order L Here)as Q.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
intros a A;exact(YfhS(set_locals ls(dec_clock x))z v Mx
(YfhQ x(set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body a(N.le_trans _ _ _ Low A)).
- exact(World site x args b ls rt z v L Here En Body).
Qed.
End QbHZ.

Module QbHa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbK Qbg QbHY QbHZ QbEi QbBf QT QaEo QaMj FirstDirectRows Qvz Qdo Qh3 QQ Qe8 Qab QdW QiA Qao QJ Qag QdP QhT QJ8 QN Qa2 QKJ Qav.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition storage_quiet f:=YfhM f&&YeH f.
Example storage_cursor_checks:
YeR Ysu storage_quiet(Yh guestFn_get_storage)=true/\
YeR Ysu storage_quiet(Yh guestFn_ws_get_storage)=true/\
YeR Ysu storage_quiet(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YfhY {F}(s t:state 64 F)root sp q:
mapped s ->YlB sp(globals s) ->
YeR Ysu storage_quiet root=true ->
lreach root s q t ->YlB sp(globals t).
Proof.
intros M Ptr Test L.
refine(YdiC root s(fun x=>YlB sp(globals x))_(proj1 M)
storage_quiet _ q t Test Ptr L).
- intros x y Eq H;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Ok Here x body ls rt r z At H En Run Flow.
apply andb_true_iff in Ok as[Good Quiet].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(YcF x z f args body ls rt r(proj1 Mx)Quiet En Run Flow)as(v& ->).
destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
pose proof(Yoz Yqa(@Yso(YlB sp)F) (@YCx(YlB sp)(YTK sp)F)YfhL storage_seed(YfhK sp))as Env.
exact(Env f Good vs body ls rt Lookup(dec_clock x)z v Mx H Run).
Qed.

Definition YIY:=Yh guestFn_ws_get_storage.
Definition YfhZ f:=f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/
f=strlit "keccak256" \/f=strlit "trie_lookup".
Definition Yfha f:=YeH f&& (arithmetic_reader 8 f||
bool_decide(f=strlit "alloc" \/f=strlit "heap_release" \/f=strlit "rlp_decode_fully" \/YfhZ f)).
Example world_checked:YeR Ysu Yfha YIY=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yfhb {F}(s t:state 64 F)args b ls rt v:
code s=Yi ->QJ.entry_call s(strlit "heap_release")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->memory t=memory s.
Proof.
intros C En Run.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
cbn[Yh guestFn_heap_release body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
exact(proj1(YeYx _ _ _ _ Run)).
Qed.

Definition Yfhc {F}(s:state 64 F)(floor:N):=
forall site x f args b ls rt z v,
lreach YIY s site x ->YN site f args ->YfhZ f ->
QJ.entry_call x f args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Yu2 x z floor.

Theorem Yfhd {F}(s t:state 64 F)floor sp ret:
mapped s ->YlB sp(globals s) ->w2n sp<=floor ->
(forall site x args,lreach YIY s site x ->YN site(strlit "rlp_decode_fully")args ->Y8 x) ->
Yfhc s floor ->evaluate(YIY,s)=(Some(panSem.Return ret),t) ->
Yu2 s t floor.
Proof.
intros M Ptr Bound Arena Leaves Run.
assert(Same:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
Yu2 s x floor ->Yu2 s y floor).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(YfJd YIY s(fun x=>Yu2 s x floor)Same Yfha _ M world_checked
_ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Check Here x b ls rt r z At H En Body Flow a High.
apply andb_true_iff in Check as[Quiet Check].
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(YcF x z f args b ls rt r(proj1 Mx)Quiet En Body Flow)as(v& ->).
rewrite<-(H a High).
apply orb_true_iff in Check as[Read|Other].
- now rewrite(proj1(FirstDirectRows.reader_entry x z f args b ls rt _(proj1 Mx)Read En Body)).
- apply bool_decide_spec in Other as[->|[->|[->|Leaf]]].
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
rewrite(Ybn2 vs b ls rt(dec_clock x)z v Lookup(proj1 Mx)Body);reflexivity.
+now rewrite(Yfhb x z args b ls rt v(proj1 Mx)En Body).
+destruct(Arena site x args At Here)as(hp&fp&top&P&O).
pose proof(YfhY s x YIY sp site M Ptr(proj1(proj2 storage_cursor_checks))At)as K.
unfold YlB,scratch_key in K;rewrite(proj2(proj2 P))in K;injection K as<-.
destruct(YcO7 x z(strlit "rlp_decode_fully")args b ls rt _ hp fp top(or_introl eq_refl)Mx P O En Body Logic.I)
as(_&_&_&Keep).
exact(Keep a(N.le_trans _ _ _ Bound High)).
+exact(Leaves site x f args b ls rt z v At Here Leaf En Body a High).
Qed.

Theorem Yfhe {F}(s:state 64 F)sp floor:
mapped s ->YlB sp(globals s) ->w2n sp<=floor ->
(forall x z v,reached Yfv s YIY x ->YlB sp(globals x) ->
evaluate(YIY,x)=(Some(panSem.Return v),z) ->
(forall site y args,lreach YIY x site y ->YN site(strlit "rlp_decode_fully")args ->Y8 y) /\
Yfhc x floor) ->
YfhW s floor.
Proof.
intros M Ptr Bound Sites site x args b ls rt z v L Here En Body.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YIY,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Fn)as ->.
pose proof(YfhY s x Yfv sp site M Ptr(proj1 storage_cursor_checks)L)as K.
destruct(Sites(set_locals ls(dec_clock x))z v
(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(QiA.call_child _ _ _ _ _ _ _ Here En))K Body)as(A&W).
exact(Yfhd(set_locals ls(dec_clock x))z floor sp v Mx K Bound A W Body).
Qed.
End QbHa.

Module QbHb.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa6y Qa72 QT QU Qa1D Qa6z Qa1C Qa7K QZ QQ Qaw QaD QbL QN QaZ QKJ Qay Qav Qa10 Q8i QiS Qa7N QfR Q7v Qa0Z Qa73 Qa1J Qa18 Qa74 Qa0X Qa0Y.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

 
Inductive below_stack(hi:N)(m:word64->word_lab 64):word64->Prop:=
|below_nil:below_stack hi m(n2w 0)
|below_push:forall q prev,w2n q+88<=hi ->m q=Word prev ->
below_stack hi m prev ->below_stack hi m q.

Lemma Yfhf hi m q:q<>n2w 0 ->below_stack hi m q ->
w2n q+88<=hi/\exists prev,m q=Word prev/\below_stack hi m prev.
Proof. intros NZ B;inversion B;subst;[contradiction|eauto]. Qed.

Lemma Yfhg fs m m' lo top hi:
witness_chain m lo scratchEnd top fs ->below_stack hi m top ->
(forall a,lo<=w2n a ->m' a=m a) ->below_stack hi m' top.
Proof.
revert top lo;induction fs as[|f fs IH];intros top lo Ch B Keep.
- cbn[witness_chain]in Ch;subst;constructor.
- destruct Ch as(NZ&Low&_&_&prev&Link&Tail).
destruct(Yfhf _ _ _ NZ B)as(End&p&L&Rest).
rewrite Link in L;injection L as<-.
apply(below_push _ _ _ prev End);[rewrite Keep by lia;exact Link|].
eapply IH;[exact Tail|exact Rest|intros;apply Keep;lia].
Qed.

Definition Yfhh {F}(s:state 64 F)hi:=
(exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=hi) /\
exists top,Ya s YbJ top/\below_stack hi(memory s)top.

Lemma Yfhi {F}(s t:state 64 F)hp fp sp root fs:
Yzl s hp fp sp root fs 1 ->evaluate(snd Ylq,s)=(None,t) ->
exists q,FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\w2n q<=w2n sp.
Proof.
intros(M&Ptr&O&Top&Mode&Chain&Owners&_)E.
rewrite(YaHe s Mode)in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct Post as[(Val&Pt&_)|[(child&Val&_&Pt&_)|(f&New&_)]].
- rewrite Val in D;rewrite(YaHf entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- rewrite Val in D;rewrite(YaHf entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(T:Ya entry YbJ root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(_&_&_&_&G&_).
exists q;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;exact(proj2(proj2 Pt))|lia].
Qed.

Lemma Yfhj {F}(s t:state 64 F)hp fp sp root fs mode hi:
Yzl s hp fp sp root fs mode ->Yfhh s hi ->
evaluate(snd Ylq,s)=(None,t) ->Yfhh t hi/\ Yu2 s t hi.
Proof.
intros Config((sp0&Ptr&Bound) &r0&T0&Stack)Run.
pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
rewrite(proj2(proj2 P))in Ptr;injection Ptr as<-.
pose proof(Yb7x s YbJ root r0 Top T0)as<-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHE s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as(next&m&_&Pt&_&NewTop&_&_&Other&_).
destruct Ch as(NZ&Lo&Size&_&prev&Link&Tail).
destruct(Yfhf _ _ _ NZ Stack)as(End&p&Lk&Rest).
rewrite Link in Lk;injection Lk as<-.
assert(Offset:w2n(root+n2w 80)%w=w2n root+80)by(rewrite Yq by lia;lia).
assert(Outside:Yu2 s t(w2n root+88))by
(intros a H;apply Other;[lia|intros ->;lia]).
split;[|intros a H;apply Outside;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists root;split;[exact NewTop|].
apply(below_push _ _ _ prev End).
+rewrite Other;[exact Link|lia|intros E;apply(f_equal w2n)in E;lia].
+eapply Yfhg;[exact Tail|exact Rest|exact Outside].
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcX _ _ _ _ Run)as(w&_& ->).
split;[|intros a H;reflexivity].
split;[exists sp;exact(conj(proj2(proj2 P))Bound)|].
exists(n2w 0);split;[|constructor].
unfold Ya,YbJ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top.
+pose proof Ch as(NZ&Lo&Size&_&prev&Link&Tail).
destruct(Yfhf _ _ _ NZ Stack)as(End&p&Lk&Rest).
rewrite Link in Lk;injection Lk as<-.
destruct f as[|slot].
*destruct(Yb73 s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia)Cap Ch Run)
as(q&L&T&Keep).
rewrite Link in L;injection L as<-.
destruct(YaG4 s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia)Cap Ch Run)
as(_&_&_&_&Pt&_).
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists prev;split;[exact T|].
eapply Yfhg;[exact Tail|exact Rest|intros;apply Keep;lia].
*destruct(proj1 Own)as(br&Br&Fit).
destruct(YaFw s t hp fp sp scratchEnd br root child slot fs 0
M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(_&_&_&_&_&Pt&_).
pose proof(Yb6t s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as Keep.
pose proof(Yb72 s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as L.
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
pose proof(Yfhg fs _(memory t)_ _ _ Tail Rest Keep)as Old.
unfold cursor_link in L;destruct(slot<? 15).
-- destruct L as[T K];exists root;split;[exact T|].
apply(below_push _ _ _ prev End);[rewrite K;exact Link|exact Old].
-- destruct L as(q&Eq&T);rewrite Link in Eq;injection Eq as<-;exists prev;auto.
- destruct(Yfhi s t hp fp sp root fs Config Run)as(next&PtrNext&LE).
destruct(Yb6v s t hp fp sp root fs M P O Top Md Ch Own Run)as(High&Cases).
pose proof(Yfhg fs _(memory t)_ _ _ Ch Stack High)as Old.
split;[|intros a H;apply High;lia].
split;[exists next;split;[exact PtrNext|lia]|].
destruct Cases as[(_&T)|(q&T&_&Link&Room&_)].
+exists root;auto.
+exists q;split;[exact T|eapply below_push;[lia|exact Link|exact Old]].
Qed.

Theorem Yfhk {F}(entry last:state 64 F)rank hi:
Y4l entry rank ->Yfhh entry hi ->
witness_prefix entry last ->Yu2 entry last hi.
Proof.
intros Ranked Start Trace.
assert(Inv:(exists n,Y4l last n) /\ Yfhh last hi/\ Yu2 entry last hi).
{ induction Trace as[|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exact Start|intros a H;reflexivity]].
- destruct IH as([n[(-> &Stop)|(h&fp&sp&root&fs&mode&C& ->)]] &Safe&Mem).
+change(eval s(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stop in Guard;injection Guard as<-;contradiction.
+destruct(YaHz(dec_clock s)t h fp sp root fs mode C Run)as(k&_&Next).
destruct(Yfhj(dec_clock s)t h fp sp root fs mode hi C Safe Run)as(End&Keep).
split;[exists k;exact Next|split;[exact End|]].
intros a Fit;rewrite(Keep a Fit);exact(Mem a Fit). }
exact(proj2(proj2 Inv)).
Qed.


Theorem witness_decoder_high {F} (s:state 64 F)hp fp sp a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
w2n sp<=w2n a ->
Yb86 s(Yh guestFn__decode_witness_node_body)a(memory s a).
Proof.
intros M P O Fit;apply Yb87.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Yb86.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4l entry(Yon(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbJ(n2w 0) /\ Ya entry Ygv(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(Yb85 _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(Yb85 _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Safe:Yfhh entry(w2n sp)).
{ split;[exists sp;exact(conj(proj2(proj2 P))(N.le_refl _))|].
exists(n2w 0);split;[unfold entry,Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]. }
pose proof(Yfhk entry u _ _ Rank Safe Path a Fit)as Kept.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _<-;exact Kept.
Qed.

Lemma Yfhl {F} (s:state 64 F)hp fp sp a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
w2n sp<=w2n a ->Yb86 s(Yh guestFn__decode_witness_node_mpt)a(memory s a).
Proof.
intros M P O Fit v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(Yadg _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply YK1 in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact(witness_decoder_high entry hp fp sp a M P O Fit _ _ Run)end.
Qed.

Lemma Yfhm {F} (s t:state 64 F)hp fp sp v a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(Yadg _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(Yfhl entry hp fp sp a M Ptr Ord Fit _ _ Run)as Kept end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbC _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(Ydq _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbC _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YQ _ _ _ _ Run M))in Look.
destruct(YaCu _ _ _ _ _ _ _ Look Ran)as[G Mem].
apply YK1 in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End QbHb.

Module QbHc.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbHb QT QU Qa1D Qa7P Qa7K QZ QaG Qgv QaP QQ Qaw QaD Qa0 QaNL QbL QrC QN QaZ Qay Qav Qa10 Q8i QiS Qa7N QfR QcK Qae Qa7G Qa0y Qa7Q QaNJ Qa1J Qo9 Qa18 Qhq Qa74 Qa0X Qa0Y.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition Yfhn {F} (s:state 64 F) :=Ya s go_key(n2w 0) /\
Ya s Ygv(n2w 0) /\ exists c,Ya s(strlit "result")c/\ w2n c+32<=scratchStart.
Lemma Yfho {F} (s t:state 64 F)hp fp sp root fs mode:
Yzl s hp fp sp root fs mode ->Ya s go_key(n2w 1) ->
evaluate(snd Ylq,s)=(None,t) ->Ya t go_key(n2w 1) \/Yfhn t.
Proof.
intros C Go Run;pose proof C as(_&_&Ord&Top&Md&Ch&_&Cases).
destruct Cases as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- left;rewrite(YaH9 s Md)in Run;unfold Ya;rewrite(Ybk go_key YaH8 eq_refl s t None Run I);exact Go.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcX _ _ _ _ Run)as(w& [= <-] & ->);right.
unfold Yfhn,Ya,Ygv,go_key in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|destruct Ord as(_&Bound&_);lia]]].
+left;rewrite(YaFt s root Md Top(proj1 Ch))in Run;unfold Ya;rewrite(Ybk go_key YaFr eq_refl s t None Run I);exact Go.
- left;rewrite(YaHe s Md)in Run;unfold Ya;rewrite(Ybk go_key YaHd eq_refl s t None Run I);exact Go.
Qed.
Theorem Yfhp {F} rank(s t:state 64 F)hp a:
Y4l s rank ->heap_mark s hp ->Ya s go_key(n2w 1) ->
scratchStart<=w2n a ->evaluate(witness_scan,s)=(None,t) ->
exists child next,Ya t(strlit "result")child/\ a<>(child+n2w 24)%w/\
heap_mark t next/\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Fit E.
destruct Ranked as[(-> &Stop)|(h&fp&sp&root&fs&mode&C& ->)].
- pose proof(Yb7x s _ _ _ Go Stop)as Eq;discriminate.
- assert(H:heap_mark s h)by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as<-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
change(eval s(fst Ylq))with(eval s(Cmp NotEqual(Var Local go_key)(panLang.Const(n2w 0))))in E.
cbn[eval]in E;rewrite Go in E;cbn[word_cmp ValWord]in E.
destruct(clock s=?0)eqn:NoClock;[discriminate E|].
destruct(evaluate(snd Ylq,dec_clock s))as[[res|]u]eqn:B.
+pose proof(YaUS _ _ _ B)as Ok;destruct res;try contradiction;discriminate E.
+destruct(Yb7b(dec_clock s)u hp fp sp root fs mode C B)as([next[U Rise]] &_).
destruct(Yfho(dec_clock s)u hp fp sp root fs mode C Go B)as[On|(Off&Md&child&Res&Room)].
*destruct(YaHz(dec_clock s)u hp fp sp root fs mode C B)as(k&Lt&R).
destruct(IH k Lt u t next R U On Fit E)as(child&final&Result&Other&End&More).
exists child,final;repeat split;assumption||lia.
*change(evaluate(witness_scan,u)=(None,t))in E;rewrite(YaAB u Off)in E;injection E as<-.
exists child,next;repeat split;[exact Res|intros Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(assert(scratchStart<=dimword 64)by(vm_compute;discriminate);lia);lia|exact U|exact Rise].
Qed.
Theorem Yfhq {F} (s:state 64 F)hp fp sp a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
scratchStart<=w2n a ->
Yb8C s(Yh guestFn__decode_witness_node_body)hp a.
Proof.
intros M P O Fit;apply Yb8D.
change(drop_declarations(Yh guestFn__decode_witness_node_body))with(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold Yb8C.
cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Y4l entry(Yon(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbJ(n2w 0) /\ Ya entry Ygv(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry)by constructor.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:L.
- injection E as Eq _;subst res;destruct(Yb85 _ entry entry Rank Start _ _ L I)as[Bad _];discriminate Bad.
- destruct(Yb85 _ entry entry Rank Start _ _ L I)as[_ Path].
assert(Go:Ya entry go_key(n2w 1))by(unfold entry,go_key,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yfhp _ entry u hp a Rank(proj1 P)Go Fit L)as(child&next&Res&Other&Ptr&Rise).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Res in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists child,next;repeat split;assumption||reflexivity.
Qed.
Lemma Yfhr {F} (s:state 64 F)hp fp sp a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
scratchStart<=w2n a ->Yb8C s(Yh guestFn__decode_witness_node_mpt)hp a.
Proof.
intros M P O Fit v t E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(e&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd&z&_&T& ->).
destruct(Yadg _ _ _ _ _ _ _ _ _ _ _ T)as(vs&pc&ls&rt&rv&mid&L&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(Yfhq entry hp fp sp a M P O Fit _ _ Run)as(child&next&Val&Other&Ptr&Rise)end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_=>destruct(Yb8F st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(-> & ->)end.
exists child,next;repeat split;assumption||reflexivity.
Qed.

Lemma Yfhs {F} (s t:state 64 F)hp fp sp v a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
scratchStart<=w2n a ->exists child next,v=ValWord child/\ a<>(child+n2w 24)%w/\ heap_mark t next/\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e&y&_&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd&endst&_&T& ->).
match type of T with evaluate(_,?entry)=_=>set(start:=entry)in*end.
destruct(Yadg _ _ _ _ _ _ _ _ _ _ _ T)as(vs&body0&ls0&sh&item&parsed&L0&Run&Tail).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(Yfhr entry hp fp sp a M Ptr Ord Fit _ _ Run)as(child&next&Val&Other&Hp&Rise)end.
assert(NoR:forall(a b:state 64 F)w,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct(YbC _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(Ydq _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbC _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya(set_var(strlit "nd")item(set_locals(locals start)parsed)) (strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval(set_var(strlit "nd")item(set_locals(locals start)parsed))) [Var Local(strlit "mark")]=Some args')in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_var set_locals code]in Look;rewrite(proj1(YQ _ _ _ _ Run M))in Look.
destruct(YaCu _ _ _ _ _ _ _ Look Ran)as[G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_=>destruct(Yb8F st _(strlit "nd")child _ ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Finish)as(-> & ->)end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
Lemma Yfht {F} (s t:state 64 F)hp fp sp root a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "nd")root ->scratchStart<=w2n a ->a<>(root+n2w 24)%w ->
evaluate(YcQW,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u& [= <-] &L&Run&Body& ->).
rewrite(proj1 M)in L.
destruct(YAw(n2w 32)pc ls rt(dec_clock s)z hp fp sp v(proj1 M)P O L Run)
as(-> &Room&Pt&Ot&Mem).
destruct(Ya4 _ _ _ _ Body)as(mid&Copy&Store).
set(start:=set_var(strlit "h") (ValWord hp) (set_locals(locals s)z))in*.
assert(H:Ya start(strlit "h")hp)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=Yi)by exact(proj1(YQ _ _ _ _ Run M)).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
destruct(copy_call_range start mid(Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32))hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yab hp(n2w 32)));lia)Copy)as(Loc&Preserve).
assert(R':Ya mid(strlit "nd")root)by(unfold Ya;rewrite Loc;exact R).
assert(H':Ya mid(strlit "h")hp)by(unfold Ya;rewrite Loc;exact H).
destruct(YbH mid u _(Var Local(strlit "h"))_ _(Ybd _ _ _ _ R')H' Store)as(_&_&Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by(right;destruct Ot as(_&Bound&_);lia).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma Yfhu {F} (s t:state 64 F)hp fp sp root a v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s(strlit "nd")root ->scratchStart<=w2n a ->a<>(root+n2w 24)%w ->
evaluate(Seq YcQa(panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall(u z:state 64 F)w,evaluate(YcQa,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(Yio YcQa eq_refl _ _ _ R). }
destruct(Ydq _ _ _ _ _ Fall E)as(mid&Prefix&Ret).
apply YK1 in Ret;subst t;change(memory mid a=memory s a).
unfold YcQa in Prefix;rewrite evaluate_eqn in Prefix;cbn[evaluate_body]in Prefix.
destruct(eval s _)as[[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(Yfht s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as<-;reflexivity.
Qed.

Theorem Yfhv {F} (s t:state 64 F)hp fp sp v a:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M P O E Fit.
assert(HighAddr:scratchStart<=w2n a)by(destruct O as(_&_&B&C&_);lia).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&empty&z&u&Args&L&Run&Rest& ->).
rewrite(proj1 M)in L.
assert(Pre:QrC.framed s(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(YaFj _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y3N _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _<-.
exact(proj2(proj2(proj2(proj2 Post)))a Fit).
- destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs1&pc1&ls1&rt1&r&looked&u1&A1&L1&R1&Next& ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(YaFl _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1&O1&P1&Below&High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ya8 _ _ _ _ _ _ _ _ Decode)as(vs2&pc2&ls2&rt2&nd&parsed&u2&A2&L2&R2&Cache& ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(YcQd:=entry)in R2 end.
pose proof(Yfhm YcQd parsed hp fp sp nd a M1 P1 O1 R2 Fit)as Keep.
destruct(Yfhs YcQd parsed hp fp sp nd a M1 P1 O1 R2 HighAddr)as(root&next& -> &Other&H&Rise).
destruct(Yadi YcQd parsed hp fp sp _ M1 P1 O1 R2)as(h&Pt&Ot).
unfold heap_mark in H;rewrite(proj1 Pt)in H;injection H as<-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Nd:Ya start(strlit "nd")root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yfhu start u2 h fp sp root a v(YQ _ _ _ _ R2 M1)Pt Ot Nd ltac:(lia)Other Cache)as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(High a Fit).
Qed.
End QbHc.

Module QbHd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbEa Qaxl QcL QzR Qcj QbHc Qas Qbg Qag FirstDirectRows QQ Qav QFE Qan8 Qm6 QaB Qhw QKJ QN QZ QT Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Theorem Yfhw {F}(e t:state 64 F)hp fp sp ws item v:
mapped e ->YaL e hp fp sp ->YbI hp fp sp ->
sourceBase<=w2n ws ->YbU e hp ws item ->
evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
Yu2 e t(w2n sp).
Proof.
intros M P O Ws Cache Run a High.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdNO _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yx item))e)in*.
destruct(Ydt2 _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yy n1=Yy e)by(unfold n1,Yy;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Yf5(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
subst t u;change(memory u1 a=memory e a).
rewrite(f_equal fst Du:memory u1=memory n1);rewrite(f_equal fst Mn1:memory n1=memory e);reflexivity.
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(Ydt2 _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(Ydh n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaL e2 hp fp sp)by(unfold YaL in*;rewrite Ge2;exact P).
assert(Cache2:YbU e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeOC e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
pose proof(YQ _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaD _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(Ydh n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot&Eb3&Eot&Hot);subst b3.
destruct(Ydh n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok&_&Eok&Hok).
destruct(Ydh n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yx item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
cbn[eval lookup_kvar]in Eot;rewrite Lt in Eot;injection Eot as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
destruct(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM)as(_&_&_&_&Ready).
assert(Bound:w2n Yz<=w2n a)by
(change(scratchStart<=w2n a);destruct O as(_&_&Fp&Sp&_);lia).
pose proof(YK2 e3 z3 stop item ok ov v3
(YaQ e3 stop item Ready)Pstop(proj2 Span)
Me3 Hot Hok Hov Run3 a Bound)as Keep.
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Yf5(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YQ _ e3 _ _ Run3 Me3)))Rt)as Dr end.
subst t u last u3.
change(memory last2 a=memory e a);rewrite(f_equal fst Dr:memory last2=memory(set_locals(locals n2)z3)).
change(memory z3 a=memory e a);rewrite Keep.
change(memory mid2 a=memory e a);rewrite(Yfhv e2 mid2 hp fp sp nv a Me2 P2 O G2 High).
exact(f_equal(fun m=>m a)(f_equal fst Mn1:memory n1=memory e)).
Qed.
End QbHd.

Module QbHe.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaw QaD QbJ Qae QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaDh QbD QaZ Qap Qhu Qdt Qay Qm2 Qex Qbc.
Import Parameters.

Import QaDi QaDj.
Definition outside_header(frame:heap_assertion)(base:word 64)(size:N):=
forall a,cells frame a ->w2n a<w2n base \/w2n base+size<=w2n a.

Definition Yfhx {F} (header:mlstring)size names p:=
forall(s t:state 64 F)base hp ret frame,
code s=Yi ->Ya s header base ->YCa names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n base+size<=w2n hp ->w2n hp<=w2n Yz ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
outside_header frame base size ->holds frame(memory s) ->holds frame(memory t).

Lemma Yfhy {F} header size names key e p:
key<>header ->@Yfhx F header size(key::names)p ->
@Yfhx F header size names(Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(Ybih _ _ _ _ _ _ Run)as(w&u&Tail&Mem);rewrite Mem.
apply(Next(set_var key(ValWord w)s)u base hp ret frame C
(Ybig _ _ _ _ _ Diff Pointer) (Ybif _ _ _ _ Scalars)Hp Floor Limit Tail Below Saved).
Qed.
Lemma Yfhz {F} header size names key args p:
key<>header ->@Yfhx F header size(key::names)p ->
@Yfhx F header size names(DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(Ybia _ _ _ _ s t ret C Run)as(fresh&bytes&alloc&u&H&Fit&High&M&Ca&G&Arg&Tail& ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc)in*;set(entry:=set_var key(ValWord hp)v)in*.
change(holds frame(memory u)).
apply(Next entry u base(Yab hp bytes)ret frame Ca
(Ybig _ _ _ _ _ Diff Pointer) (Ybif _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(Yab hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.

Lemma Yfi0 {F} header size names off e p:
w2n off+8<=size ->scalar_field names e=true ->@Yfhx F header size names p ->
@Yfhx F header size names(Seq(Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(YaAK _ _ _ Scalar Names)as(v&V).
assert(A:eval s(Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w))by exact(Ybd s header base off Ptr).
destruct(Ydq _ _ _ _ _(Ymh(Store(Op Add[Var Local header;Const off])e)eq_refl)Run)
as(u&Store&Tail).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite A,V in Store.
cbn[ValWord flatten mem_stores]in Store;unfold mem_store in Store.
destruct(classical_dec _)in Store;[injection Store as<-|discriminate Store].
set(u:=set_memory(combin.UPDATE(base+off)%w v(memory s))s)in*.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt Yz);lia].
Qed.
Lemma Yfi1 {F} header size names e:@Yfhx F header size names(panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _<-;exact Hold.
Qed.

Lemma Yfi2 {F} header size names key g(constant:word 64)p:
key<>header ->@Yfhx F header size names p ->
@Yfhx F header size names
(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try discriminate Run.
destruct(negb _)in Run.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate].
assert(Scalars:YCa names(set_var key(ValWord constant)s)).
{ intros k In;apply(Ybif names key s constant Names k);right;exact In. }
exact(Next(set_var key(ValWord constant)s)t base hp ret frame C
(Ybig _ _ _ _ _ Diff Ptr)Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip)in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.

Lemma Yfi3 {F} header names bytes tail(s t:state 64 F)hp ret frame:
@Yfhx F header(w2n bytes)names tail ->
code s=Yi ->YCa names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp(w2n bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(Ybia _ _ _ _ s t ret C Run)
as(base&size&mid&fin&H&Fits&Hi&Mem&Code&G&Args&Tail& ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size])in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid)in*;set(entry:=set_var header(ValWord hp)v)in*.
change(holds frame(memory fin)).
apply(Frame entry fin hp(Yab hp bytes)ret frame Code);try assumption.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(Ybif names header v hp Names k);right;exact In.
- unfold entry,v;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
Lemma Yfi4 {F}:
@Yfhx F(strlit "t") (w2n Ybio)[strlit "key_len";strlit "cap"]Ybip.
Proof.
cbv[Ybip Yh guestFn_htab_new body].
repeat first[solve[apply Yfi1]|
apply Yfi2;[discriminate|]|
apply Yfhy;[discriminate|]|
apply Yfhz;[discriminate|]|
apply Yfi0;[vm_compute;discriminate||reflexivity|vm_compute;reflexivity|]].
Qed.

Theorem Yfi5 {F} (s t:state 64 F)hp key_len cap ret frame:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yz ->Ya s(strlit "key_len")key_len ->Ya s(strlit "cap")cap ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp(w2n Ybio) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(Yfi3(strlit "t") [strlit "key_len";strlit "cap"]Ybio Ybip s t hp ret frame
Yfi4 C);try assumption.
intros k[<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End QbHe.

Module QbHf.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Import QeT QcC Qqr Qgb Qfj Qlt Qay Qjd.
Import list.
Import extra.
Local Opaque evaluate Yi.
Definition Yfi6(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "written");e;Const(n2w 1)].

Theorem Yfi7 {F}(s t:state 64 F)tab stop e:
mapped s ->Ya s(strlit "written")tab ->YxE s tab stop 20 24 ->
evaluate(Yfi6 e,s)=(None,t) ->
globals t=globals s/\ locals t=locals s/\Yo t stop/\
YGN t stop tab 20 24(YvH YzV tab 24) /\
forall a,w2n a+8<=w2n tab \/w2n stop<=w2n a ->memory t a=memory s a.
Proof.
intros M W(Hp&Al&Size&New)Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W in Args;destruct(eval s e)as[val|]eqn:Read in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:B in Look;[|discriminate Look].
injection Look as P L R;subst p ls rt.
apply Bool.andb_true_iff in B as[_ Sh];apply bool_decide_spec in Sh.
inversion Sh as[|a b rest vals E S];subst;inversion S as[|a b rest vals Shape Tail];subst.
destruct(QbD.Ye9 val(eq_sym Shape))as(k& ->).
match type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(T:Ya en(strlit "t")tab/\Ya en(strlit "key")k/\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T&K&V).
destruct(Ybln en u tab stop 20 24 YzV k(n2w 1)rv New ltac:(intros b len H;contradiction)Hp(proj2 Size)M T K V Body)
as(Ptr&Ready&_).
destruct New as(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&Sep).
assert(Ix:w2n(n2w 1:word 64)<=2*half)by(change(1<=2*half);lia).
assert(Pos:w2n(n2w 0:word 64)<2*half)by(change(0<2*half);lia).
pose proof(proj1(YbWh en u tab _ 20 24 ks ns ord _ _(Word(n2w 1))rv M T V Empty Head Ix Pos Lay Body))as G.
split;[exact G|split;[reflexivity|split;[exact Ptr|split;[exact Ready|]]]].
intros addr Outside;apply(YbcK en u tab _ 20 24 ks ns ord _ _(Word(n2w 1))rv M T V Empty Head Ix Pos Lay Body).
unfold Y1s;lia.
Qed.
End QbHf.

Module QbHg.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Theorem Yfi8 {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->Yo s hp ->sourceBase<=w2n hp ->
Ya s(strlit "key_len")(n2w 20) ->Ya s(strlit "cap")(n2w 8) ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->
rv=ValWord hp/\(exists stop,YxE t hp stop 20 24) /\ scan t/\
forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own H Low K C Run.
pose proof(proj1(proj1 Gr))as(h&os&fs&warm&Ptr&A&Hi&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Y1S s t hp 20 24 4 rv M H Low Hi A ltac:(vm_compute;reflexivity)K C Run)
as(Id&top&New).
pose proof New as(End&Al&Size&_).
pose proof(Ybn8 s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact Id|split;[now exists top|split;[|intros a[Before|After];[exact(Keep a Before)|]]]].
2:{ exact(Yfi5 s t hp _ _ rv(YiB a(memory s a)) (proj1 M)H Hi K C Run(fun x Eq=>or_intror(eq_ind_r(fun y=>w2n hp+88<=w2n y)After Eq))eq_refl). }
refine(Yeoy s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp top 48
ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H End Al ltac:(lia)_ D B _).
- intros key InK;pose proof((proj1(forallb_forall _ _))YeIL key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yap key _ Closed(_,s)(proj1 M)Checked _ _ Run).
- intros a Fit _;exact(Keep a Fit).
Qed.

Import list.
Import extra.
Definition Yfi9:list(exp 64):=[Const(n2w 20);Const(n2w 8)].

Local Opaque evaluate Yi.
Lemma YfiA {F}(s:state 64 F)p ls rt:
code s=Yi ->QJ.entry_call s(strlit "htab_new")Yfi9 p ls rt ->
p=Yh guestFn_htab_new/\Ya(set_locals ls(dec_clock s))(strlit "key_len")(n2w 20) /\
Ya(set_locals ls(dec_clock s))(strlit "cap")(n2w 8).
Proof.
intros C(vs&Args&Look&_).
cbn[Yfi9 extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite C in Look. rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as P L R. subst p ls rt.
split;[reflexivity|split];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Theorem YfiB {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby u msg in
mapped s ->scan(set_locals ls(dec_clock s)) ->owns fence(w2n first-w2n fence) ->
QJ.entry_call s(strlit "htab_new")Yfi9 p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists hp stop,Yo s hp/\rv=ValWord hp/\YxE t hp stop 20 24/\scan t/\
forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own Enter Run.
destruct(YfiA s p ls rt(proj1 M)Enter)as(-> &K&C).
pose proof(proj1(proj1 Gr))as(hp&os&fs&warm&Ptr&_).
destruct(YeHv _ bs tx msg fence first owns(proj1(proj1 Gr)))
as(h&row&d&ac&sc&H&_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YcA _ hp _ _ _ _ Rep Base Wide(Yx row)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
match type of Run with evaluate(_,?en)=_=>
destruct(Yfi8 en t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv
M Gr Own Ptr ltac:(lia)
K C Run)as(Id& (stop&New) &Scan&Keep)end.
exists hp,stop;exact(conj Ptr(conj Id(conj New(conj Scan Keep)))).
Qed.
End QbHg.

Module Q6y.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Import QbHg Qwe Qkw Qjs.
Local Opaque evaluate Yi.
Local Example constructor_safe:evm_safe_callee 4(strlit "htab_new")=true.
Proof. vm_compute;reflexivity. Qed.

Definition YfiC {F}(s t:state 64 F):=
forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.

Theorem YfiD {F} root(start s t:state 64 F)key q raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby u msg in
let binding:=DecCall key One(strlit "htab_new")Yfi9 q in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->reached root start binding s ->
evaluate(binding,s)=(Ydt raised ret,t) ->
exists hp stop next last,Yo s hp/\Ya next key hp/\YxE next hp stop 20 24/\scan next/\
reached root start q next/\evaluate(q,next)=(Ydt raised ret,last) /\Yl t=Yl last/\
YfiC s next/\(forall k,k<>key ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\
forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan binding M Seed Own At Run.
destruct(Yd7w raised root start s t key One _ _ q ret(proj1 M)
(Ym7 4 _ constructor_safe)At Run)as(vs&p&ls&rt&val&mid&last&Args&Look&Call&E&Next&Tail&Frame).
assert(Tick:clock s<>0).
{ intro Z;unfold binding in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;destruct raised;discriminate. }
assert(Ent:QJ.entry_call s(strlit "htab_new")Yfi9 p ls rt)by(exists vs;auto).
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:forall(x y:state 64 F),mapped x ->memory y=memory x ->globals y=globals x ->
memaddrs y=memaddrs x ->be y=be x ->scan x ->scan y).
{ intros x y Mx Mem G D B;exact(Yx6 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mx Mem G D B Own). }
destruct(YfiB s mid bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt val
M(Same s en M eq_refl eq_refl eq_refl eq_refl Seed)Own Ent E)as(hp&stop&H& -> &New&Gr&Keep).
set(next:=set_var key(ValWord hp)(set_locals(locals s)mid))in*.
exists hp,stop,next,last;split;[exact H|split].
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split;[exact New|split;[exact(Same mid next(YQ _ en _ _ E M)eq_refl eq_refl eq_refl eq_refl Gr)|]].
split;[exact Next|split;[exact Tail|split;[exact Frame|split]]].
+destruct(YfiA s p ls rt(proj1 M)Ent)as(-> &_).
intros k I;pose proof((proj1(forallb_forall _ _))YeIL k I)as Q.
apply Bool.andb_true_iff in Q as[A B];exact(Yap k _ A(_,en)(proj1 M)B _ _ E).
+split;[|exact Keep].
intros k Ne;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Q6y.

Module QF1.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Import QeT QcC Qqr Qgb Qfj Qlt Qay Qjd.
Import list.
Import extra.
Import QbHf Q6y Qb2 Qdz Q3h Qb8L Qgm Qcc Qit Qbu.
Local Opaque evaluate Yi.
Definition Ymd:word 64:=n2w 88.
Definition YfiE {F}(s:state 64 F)tab:=YNX s Ymd tab 20 24.
Lemma YfiF {F}(s:state 64 F)tab stop:
Yo s stop ->aligned 3 stop ->w2n stop<=w2n Yz ->sourceBase<=w2n tab ->
YGN s stop tab 20 24(YvH YzV tab 24) ->YfiE s tab.
Proof.
intros Hp Al Hi Base(ks&ns&ord&half&pos&next&_&Ready&Range&Count&Min&Ak&An&Ao&End).
apply(YekZ s stop Ymd tab 20 24);try assumption.
exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End)))))))].
intros b len(-> & ->);pose proof Ready as(((Ranges&KeyStart&KeyEnd&_) &_) &_).
destruct Ranges as(NodeStart&NodeEnd&OrderEnd).
unfold YnB,YU;change(w2n Ymd)with 88;change sourceBase with 2701131776 in Base;lia.
Qed.
Theorem YfiG {F}(s t:state 64 F)tab ptr e:
mapped s ->Ya s(strlit "written")tab ->eval s e=Some(ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
YfiE s tab ->evaluate(Yfi6 e,s)=(None,t) ->
YfiE t tab/\ YfiC s t/\ locals t=locals s/\
(exists hp top,Yo s hp/\Yo t top/\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros M W Key Lower Upper State Run.
assert(Fit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
assert(Cover:forall a,Ycy ptr 20 a ->YB Ymd(w2n tab-w2n Ymd)a).
{ intros a(j&J& ->);unfold YB;rewrite(Yns ptr 20 j Fit J);change(w2n Ymd)with 88;
change sourceBase with 2701131776 in Lower;pose proof(N.div_mod(w2n ptr+j)8 ltac:(discriminate));
pose proof(N.mod_lt(w2n ptr+j)8 ltac:(discriminate));lia. }
destruct(Yeka s t(strlit "written")e Ymd tab ptr 20 24 3 M Run W Key ltac:(lia)
(YbbF _(or_introl eq_refl))eq_refl ltac:(lia) (N.le_refl 88)ltac:(change(w2n Ymd)with 88;change sourceBase with 2701131776 in Lower;lia)
Fit Cover State)as(St&Low&Grow&Loc&Dom&Byte&Code&Names).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W,Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as P L R;subst p ls rt.
match type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(T:Ya en(strlit "t")tab/\Ya en(strlit "key")ptr/\Ya en(strlit "value")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T&K&V).
split;[exact St|split].
- intros k InK;destruct InK as[<-|[<-|[<-|[<-|[]]]]];try(apply Names;unfold Yhv;cbn[List.In];tauto).
apply(Yczl en u rv(proj1 M)Body);unfold YwA;cbn[List.map List.In];tauto.
- split;[exact Loc|split;[exact Grow|]].
intros a[Below|High].
+destruct(N.le_gt_cases 88(w2n a))as[InRange|Out].
*apply Low;unfold YB;change(w2n Ymd)with 88;lia.
*assert(Bad:~memaddrs en a).
{ change(~memaddrs s a);rewrite(proj2 M);intros Inside;pose proof(proj1(YB5 a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia. }
exact(Yf33 en u _ _ a(proj1 M)Bad(Yaws _ _ _ _ Fn)Body).
+destruct State as(hp&ar&H&Al&Lim&Ct&Sep).
destruct Ct as(Min&Ak&An&Ao&End& [(Lay&Head&Empty)|(pos&next&Ready&Range&Count)]).
*apply(YbcK en u tab(n2w 1)20 24(array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (YcZ ar) (Word(n2w 1))rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia)ltac:(change(0<2*array_half ar);lia)Lay Body);unfold Y1s;lia.
*pose proof Ready as(((Ranges&_) &_) &_);destruct Ranges as(Lo&Mid&Hi).
exact(YcPN en u tab hp _ _ _ pos 20 24 _ next(Word(n2w 1))ptr rv Ready(proj1 Range)(proj2 Range)
ltac:(lia)ltac:(change(2<=2*array_half ar);lia)H ltac:(lia)Lim M T V K(YbbF _(or_introl eq_refl))Body a High).
Qed.
End QF1.

Module QBw.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qjd QF1 QbQ Qas QbA Qdc Qa5 Qaq Qdz Qad Qae QZ.
Open Scope N_scope.
Definition auth_row tab a:=Build_table_instance tab 20 3 a.
Definition Yig {F}(s:state 64 F)written second:=
exists hp a b,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
YdP s hp(YsH Ymd written) [auth_row written a;auth_row second b].

Theorem Y8W {F}(s:state 64 F)written second stop:
sourceBase<=w2n written ->w2n written+88<=w2n second ->
YAr s Ymd written 20 24 second ->YxE s second stop 20 24 ->
Yig s written second.
Proof.
intros Base Order(hp&a&H&Al&Max&First&Apart&End)New.
pose proof(created_state s Ymd second stop 20 24 New ltac:(change(w2n Ymd)with 88;change sourceBase with 2701131776 in Base;lia))
as(hp2&b&H2&_&_&Second&_).
unfold Yo in H,H2;rewrite H in H2;injection H2 as<-.
set(x:=auth_row written a);set(y:=auth_row second b);exists hp,a,b;split;[exact H|split;[exact Al|split;[exact Max|]]].
change(YdP s hp(YsH Ymd written)[x;y]).
assert(Wid:Yky 20)by exact(YbbF _(or_introl eq_refl)).
assert(Wide:8<=24)by lia.
assert(B2:sourceBase<=w2n second)by lia.
assert(X:YaB s hp x)by exact(conj Base(conj Wid(conj Wide First))).
assert(Y:YaB s hp y)by exact(conj B2(conj Wid(conj Wide Second))).
assert(Ax:Yav(YsH Ymd written)x).
{ apply(proj2(Yfg _ _));intros d k(-> & ->);exact Apart. }
assert(Lo:w2n Ymd<=w2n written)by(change(w2n Ymd)with 88;change sourceBase with 2701131776 in Base;lia).
assert(Ay:Yav(YsH Ymd written)y).
{ intros d k c len(-> & ->)Seg;left;pose proof(proj1(Yda s hp y c len Y Seg))as Low;change(w2n second<=w2n c)in Low;lia. }
assert(XY:Yav(YZ x)y).
{ intros d k c len Sd Sc;left;pose proof(End d k Sd);pose proof(proj1(Yda s hp y c len Y Sc))as Low;change(w2n second<=w2n c)in Low;lia. }
split.
- intros z[<-|[<-|[]]];auto.
- intros z v[<-|[<-|[]]][<-|[<-|[]]]Ne;try contradiction;auto using YDt.
Qed.

Theorem YuD {F}(s t:state 64 F)written second hp top:
Yig s written second ->Yo s hp ->Yo t top ->aligned 3 top ->
w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n written<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n written<=w2n second ->Yig t written second.
Proof.
intros(h&a&b&H&A&Cap&Gr)Hp Top Al Sz Dom Byte Mem Order.
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists top,a,b;split;[exact Top|split;[exact Al|split;[lia|]]].
apply(Yw6 s t hp top _ _ Gr(proj1 Sz)Dom Byte).
intros row d k cell Row Seg(Lo&Hi);pose proof(proj1(proj1 Gr row Row))as Ready.
destruct(Yda s hp row d k Ready Seg)as(Low&End).
apply Mem;[|lia];destruct Row as[<-|[<-|[]]];cbn[auth_row Yx]in Low;lia.
Qed.

Lemma Yun {F}(s:state 64 F)written second hp:
Yig s written second ->Yo s hp ->w2n written+88<=w2n hp.
Proof.
intros(h&a&b&H&A&Cap&Gr)Hp;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exact(proj2(Yda s hp(auth_row written a)written 88
(proj1(proj1 Gr _(or_introl eq_refl)))(or_introl(conj eq_refl eq_refl)))).
Qed.
End QBw.

Module QbHh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBw QHu Qdc Qas QbA Qa5 Qaq Qjd QU QaB Qae Qad QF1 QY QQ QJ QQm Qhw Qcp QbQ QaU Qnk QZz Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qoh Qib QaI Qly Qag Qac Qm6 QN QJ QlS Qfi Qaf.
Import lemmas.
Import Qb70 QaR Qbt Qbb QaH QaQ QaW QaA Qax6 Qnk QqE Qwe Qci.

Import Q1B QbN Qcv QiY QaM Qcs Qao Qqe Qft QfO QaS Qdy Qax Qbl QfM QhT Qa2 Qab Qaa QJ.

Definition YvI:=Yh guestFn_ws_get_account_optional.
Example witness_frontier_checks:
YjS[]YvI=true/\ YhI YvI=true/\
excludes_site YlQ Yl2 YvI=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YfiH {F}(s t:state 64 F)hp out:
code s=Yi ->base_addr s=n2w sourceBase ->Yo s hp ->
sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(YvI,s)=(out,t) ->Y7e out ->
exists top,Yo t top/\ aligned 3 top/\ w2n hp<=w2n top<=w2n Yz.
Proof.
intros C Base H Low A Cap Run Resume.
destruct witness_frontier_checks as(Marks&Pure&No).
assert(Init:Ygd s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:YTD YvI s 0).
{ apply(Yb2I YvI s C Marks);intros lower Old key sh tail st Visit Bound.
exact(YbL2 YvI s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(Yv5 YvI s 0 C Base Rel(YvI,s) (reached_root _ _)Pure _ t Run Resume(N.le_0_l _)Init)
as(top&Top&_&_&Al).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YU5 _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h&Ptr&Size).
rewrite Top in Ptr;injection Ptr as<-;exists top;auto.
Qed.
End QbHh.

Module QbHi.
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
Import QaA QKp Qar QBM QhE Qb8 QY QT QBn Qa3 Qun QdI FirstDirectRows Qzu QGW QMX Qvz QAT QGa QB8 QZ Qap QlI Qmy Qh3 QFG QQ Qa8 QgD Qaw QaD QjV Qao Qbz Qjh Qb94 Qbj QaI QN Qaq Qyw Qas Qnw Qa2 Qaz Qby QFg QaQ QeP Qcp Qay Qae Qzw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Import QZ5 Qjg.
Section Sload.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64).
Definition sinv(x:state 64 F):=mapped x/\Yam x bs pl rows n bo arr tx log builder msg fence first/\
(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) /\Ybg x ev msg.
Hypotheses(M:mapped h)(Rh:Yam h bs pl rows n bo arr tx log builder msg fence first)
(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))(Fr:YH ev)(Links:Ybg h ev msg)
(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))(K88:88<=w2n kb)(KB:w2n kb+128<=w2n bs)
(Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)))(Order:Yaj bs tx).
Definition link_cell(a:word 64):=a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Lemma links_keep(x y:state 64 F):Ybg x ev msg ->(forall a,link_cell a ->memory y a=memory x a) ->Ybg y ev msg.
Proof.
intros(L1&L2)K;unfold Ybg,Yaa in*.
rewrite(K(ev+n2w 168)%w ltac:(left;reflexivity)),(K(ev+n2w 176)%w ltac:(right;left;reflexivity)),
(K(msg+n2w 152)%w ltac:(right;right;left;reflexivity)),(K(msg+n2w 160)%w ltac:(right;right;right;reflexivity));split;assumption.
Qed.
 
Lemma link_bounds a:link_cell a ->w2n tx<=w2n a/\(w2n a=w2n ev+168 \/w2n a=w2n ev+176 \/w2n a+8<=w2n ev).
Proof.
pose proof Rh as(hp&_&_&_&Py&_&Hy&BsTx&TxF&FM&MF&FH&_).
pose proof(Ytu ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi;change scratchStart with 2952790016 in EvLo.
rewrite YEN in Hy.
intros[->|[->|[->| ->]]];rewrite Yq by(first[change(dimword 64)with 18446744073709551616;lia|pose proof(w2n_lt first);lia]);lia.
Qed.
Lemma rfq_of(x:state 64 F):Yam x bs pl rows n bo arr tx log builder msg fence first ->
rfq x bs pl rows n bo arr tx log builder msg fence first(YEv ev kb).
Proof. intros Rx;exact(YRS x _ _ _ _ _ _ _ _ _ _ _ _ ev kb(YRR x _ _ _ _ _ _ _ _ _ _ _ _ _ Rx(YRQ x _ _ _ _ _ _ _ _ _ _ _ _ _ K88 KB))). Qed.
 
Lemma sinv_step(x t:state 64 F)(W:word 64->Prop):sinv x ->code t=Yi ->globals t=globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall a,~W a ->memory t a=memory x a) ->(forall a,YEv ev kb a ->~W a) ->(forall a,link_cell a ->~W a) ->sinv t.
Proof.
intros(Mx&Rx&Gx&Lx)C G D B Keep Sl Ll.
split;[split;[exact C|rewrite D;exact(proj2 Mx)]|].
split;[exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeXd x t _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_of x Rx)G D B(fun a Sa=>Keep a(Sl a Sa))))|].
split;[rewrite G;exact Gx|exact(links_keep x t Lx(fun a La=>Keep a(Ll a La)))].
Qed.


Lemma ev_off a k:k<=184 ->(YEv ev kb a \/link_cell a) ->k<>168 ->k<>176 ->a<>(ev+n2w k)%w.
Proof.
intros K[S|Lc]N1 N2 Q;subst a.
- destruct S as(S&_);pose proof(Ytu ev Fr)as(EvHi&EvLo);change scratchStart with 2952790016 in S,EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof(Ytu ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
destruct(link_bounds _ Lc)as(_&B);rewrite Yq in B by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
 
Definition cold(x:state 64 F):=exists fl a b,YeT x fl ev a b/\w2n fl<=w2n Yz/\
Yav(fun c l=>c=kb/\l=32)a/\Yav(fun c l=>c=kb/\l=32)b.
Lemma ev_high k:k<=184 ->w2n Yz<=w2n(ev+n2w k)%w.
Proof.
intros K;pose proof(Ytu ev Fr)as(EvHi&EvLo);change scratchStart with 2952790016 in EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite YEN,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cold_step(x t:state 64 F)(W:word 64->Prop):cold x ->memaddrs t=memaddrs x ->be t=be x ->(forall a,~W a ->memory t a=memory x a) ->
(forall a,link_cell a ->~W a) ->(forall a,W a ->w2n Yz<=w2n a \/~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a)) ->cold t.
Proof.
intros(fl&a&b& (Pa&Pb&Wa&Wb&Ra&Rb&Ap&Ca&Cb) &Fl&Ka&Kb2)D B Keep Lw Ww.
assert(L168:Yaa(memory t)ev 168=Yaa(memory x)ev 168)by(unfold Yaa;f_equal;apply Keep;apply Lw;left;reflexivity).
assert(L176:Yaa(memory t)ev 176=Yaa(memory x)ev 176)by(unfold Yaa;f_equal;apply Keep;apply Lw;right;left;reflexivity).
assert(Tr:forall r,YaP x fl r ->Yav(fun c l=>c=kb/\l=32)r ->YaP t fl r).
{ intros r Row Sep;pose proof Row as((Base&Width&Wide&Contents) &_).
apply(Yep x t fl r Row D B);intros base len cell Seg Cn;apply Keep;intros Wc.
pose proof(Sep kb 32 base len(conj eq_refl eq_refl)Seg)as Sa.
pose proof(YcA x fl _ _ _ _ Contents Base Wide base len Seg)as(_&_&End).
unfold YB,YU in*;destruct(Ww cell Wc)as[H|H];lia. }
exists fl,a,b;split;[split;[rewrite L168;exact Pa|split;[rewrite L176;exact Pb|split;[exact Wa|split;[exact Wb|split;[exact(Tr a Ra Ka)|split;[exact(Tr b Rb Kb2)|exact(conj Ap(conj Ca Cb))]]]]]]|].
split;[exact Fl|split;[exact Ka|exact Kb2]].
Qed.
 
Local Definition saved(x:state 64 F)ws item:=
YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Definition reads(x:state 64 F)ws item:=
YfaT ws item x bs pl rows n bo arr tx log builder msg fence first.
Local Definition forwards(x y:state 64 F):=forall ws item,saved x ws item ->reads y ws item.

Theorem wsk_sinv(x z:state 64 F):sinv x ->cold x ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_storage_key")[Var Local(strlit "target");Var Local(strlit "key")],x)=(None,z) ->sinv z/\forwards x z.
Proof.
intros(Mx&Rx&Gx&Lx)(fl&a&b&Car&_&_&_)E.
pose proof(proj1 Mx)as C.
pose proof Car as(_&Pb0&_&Wb0&_).
destruct(YbC _ _ x z None E Logic.I)as(vs&p&ls&rt&v&u&_&Lk&Run&_& ->).
unfold lookup_code in Lk;rewrite C,YwC in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(c:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs))(dec_clock x))in*.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDP in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact(proj2 Gx).
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhH x c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD3 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yit x c1 fl ev a b eq_refl Car)Lx Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbC _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact(proj1 Gx)).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeYy x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8t x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)
by exact(YhH z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YTG e hp fl ev msg old fresh warm a b _ Wm Gr(Yit z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Member:List.In b((old++fresh)++warm))by(rewrite Warm;apply in_or_app;right;cbn;auto).
pose proof(Yf5L e bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b
Layout Member ltac:(rewrite Wb0;lia))as Key.
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]).
rewrite<-Tb in T.
pose proof(YeZ8 e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp(YE bs)(n2w 1)v2
Re warm160 Field Tb2 Hp Al Lim Key Me T K V Run2)as Ru2.
assert(Keep:forall c len,YS bs pl rows n bo arr tx log builder fence first c len ->
forall w,YB c len w ->memory u2 w=memory e w).
{ intros base0 len Own w Cell.
apply(YGT e u2 hp b _ _ v2 w(proj1 Tb2)Hp Lim Me T K V Run2).
destruct(Bounds _ _ Own)as(Lo&Size&End).
exists base0,len;split;[exact Lo|split;[exact Size|split;[exact End|split;[|exact Cell]]]].
exact(proj1(Yfg _ b)(proj2(proj1 Gr b Member))_ _ Own). }
pose proof(YeYu e u2 hp b _ _ v2 Tb2 Hp Lim Me T K V Run2)as High.
destruct(YoS e u2 hp v2 Me Hp Al Lim Run2)as(Keys&_).
pose proof(YbG sk_key _(Ybx sk_key 8)_ sk_setter_check e u2 _(proj1 Me)Run2)as Gsk.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2&_&B2&_).
assert(C2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)Cx1).
destruct(YeYx _ _ _ _ Er)as(Mu&Gu&Du&Bu&Cu).
cbn[set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
pose proof Re as(hq&oq&fq&wq&Hq&_&LimH&_&_&FM&MF&FH&_).
pose proof(Ytu ev Fr)as(EvHi&EvLo).
unfold YcQ;cbn[set_locals].
match goal with|- sinv ?zz/\_=>
assert(Mz:memory zz=memory u1)by reflexivity;assert(Gz:globals zz=globals u1)by reflexivity;
assert(Dz:memaddrs zz=memaddrs u1)by reflexivity;assert(Bz:be zz=be u1)by reflexivity;assert(Cz:code zz=code u1)by reflexivity;
set(zv:=zz)in*end.
split.
2:{ intros ws item Input.
pose proof(Yfag x e ws item kb bs pl rows n bo arr tx log builder msg fence first Input K88 KB Order
G1 D1 B1(fun addr _ _=>U1 addr))as Start.
destruct Start as(Cache&Away&_&ht&os&fs&ws' &Lay&Apart).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_).
destruct(YTG e ht fl ev msg os fs ws' a b _ Rows Group
(Yit z1 e fl ev a b eq_refl Car1)Lz1)as(Ews&_).
assert(Bin:List.In b ws')by(rewrite Ews;cbn;auto).
pose proof(Yfae e u2 ws item bs pl rows n bo arr tx log builder msg fence first ht os fs ws' b _ _ v2
Lay Cache(fun r I=>Apart r(in_or_app _ _ _(or_introl I)))Bin
(Apart b(in_or_app _ _ _(or_intror Bin)))Me T K V Run2 Ru2)as Post.
exact(Yfac u2 zv ws item bs pl rows n bo arr tx log builder msg fence first
Post Away Order(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu)(fun addr _=>f_equal(fun mem=>mem addr)(eq_trans Mz Mu))). }
split;[split;[rewrite Cz,Cu;exact C2|rewrite Dz,Du,D2;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]|].
split;[exact(YhH u2 zv _ _ _ _ _ _ _ _ _ _ _ _ Ru2(eq_trans Mz Mu)(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu))|].
split.
- rewrite Gz,Gu;split.
+rewrite(Keys(strlit "ev")ltac:(cbn;tauto));exact Ev1.
+rewrite Gsk;change(FLOOKUP(globals z1)sk_key=Some(ValWord(YE bs)));rewrite G1;exact(proj2 Gx).
- apply(links_keep e zv Lz1);intros a0 La;rewrite Mz,Mu.
destruct La as[-> |[-> |[-> | ->]]].
+apply High;exact(ev_high 168 ltac:(lia)).
+apply High;exact(ev_high 176 ltac:(lia)).
+apply(Keep fence(w2n first-w2n fence)ltac:(right;split;reflexivity));unfold YB;rewrite YEN in LimH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply(Keep fence(w2n first-w2n fence)ltac:(right;split;reflexivity));unfold YB;rewrite YEN in LimH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Hypothesis Cold:cold h.
Ltac snc E0 Hc Hg:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|destruct Hc].
 
Theorem YfiI(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YN q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y/\(g=strlit "get_storage" ->forwards h y) /\(g=strlit "warm_storage_key" ->cold y).
Proof.
intros L Hc Hg.
pose proof(proj1 M)as C.
assert(S0:sinv h)by(split;[exact M|split;[exact Rh|split;[exact(conj Ev Sk)|exact Links]]]).
pose proof Rh as(hp0&_&_&_&Py&_&Hy&BsTx&TxF&FM&MF&FH&_).
assert(Kfit:w2n kb+32<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_op_sload body]in L.
apply YgU in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[snc E0 Hc Hg|].
destruct(YeXg h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
assert(S1:sinv x1).
{ refine(sinv_step h x1(fun a=>a=(ev+n2w 16)%w)S0(eq_trans C1 C)G1 D1 B1 _ _ _).
- intros a Na;exact(M1 a Na).
- intros a Sa Q;exact(ev_off a 16 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q). }
assert(Q1:cold x1).
{ refine(cold_step h x1(fun a=>a=(ev+n2w 16)%w)Cold D1 B1(fun a Na=>M1 a Na)_ _).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q).
- intros a ->;left;exact(ev_high 16 ltac:(lia)). }
apply YlP in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[snc E0 Hc Hg|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
assert(Q2:cold x2)by(destruct Q1 as(fl&a&b&Car&Rest);exists fl,a,b;exact(conj(Yit x1 x2 fl ev a b eq_refl Car)Rest)).
assert(S2:sinv x2)by(destruct S1 as(Ma&Ra&Ga&La);split;[exact Ma|split;[exact(YhH x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply YeD in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg|].
destruct(YeXi x2 x3 _ _ kb ltac:(exact(proj1(proj1 S2)))ltac:(unfold x2;lk;reflexivity)Kfit E3)as(G3&D3&B3&C3&L3&M3).
assert(S3:sinv x3).
{ refine(sinv_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))S2 ltac:(rewrite C3;exact(proj1(proj1 S2)))G3 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a(_&Sa)Q;exact(Q Sa).
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T&_);lia. }
assert(Q3:cold x3).
{ refine(cold_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))Q2 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T&_);lia.
- intros a Wa;right;exact Wa. }
apply YlP in L;destruct L as[[E0 _]|(v4&_&_&L)];[snc E0 Hc Hg|].
set(x4:=set_var(strlit "target")v4 x3)in L.
assert(Q4:cold x4)by(destruct Q3 as(fl&a&b&Car&Rest);exists fl,a,b;exact(conj(Yit x3 x4 fl ev a b eq_refl Car)Rest)).
assert(S4:sinv x4)by(destruct S3 as(Ma&Ra&Ga&La);split;[exact Ma|split;[exact(YhH x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply YgU in L;destruct L as[[E0 _]|(b5&ls5&rt5&v5&z5&En5&Run5&_&_&L)];[snc E0 Hc Hg|].
assert(C4:code x4=Yi)by exact(proj1(proj1 S4)).
pose proof(Qh3.lookup_body x4 _ _ _ _ _ _ _ _ C4 En5 YKI)as ->.
assert(Sk4:FLOOKUP(globals(set_locals ls5(dec_clock x4)))sk_key=Some(ValWord(YE bs))).
{ change(FLOOKUP(globals x4)sk_key=Some(ValWord(YE bs)));destruct S4 as(_&_&Ga&_);exact(proj2 Ga). }
destruct(YLw(set_locals ls5(dec_clock x4))z5 v5(YE bs)C4 Sk4 ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run5)as(G5&D5&B5&C5&M5&R5f).
set(x5:=set_var(strlit "warm")v5(set_locals(locals x4)z5))in L.
assert(P5:forall ws item,saved h ws item ->saved x5 ws item).
{ intros ws item Start.
pose proof(Yfag h x2 ws item kb bs pl rows n bo arr tx log builder msg fence first
Start K88 KB Order G1 D1 B1 ltac:(intros a Low _ _;apply M1;intros ->;pose proof(ev_high 16 ltac:(lia));lia))as P2.
pose proof(Yfag x2 x4 ws item kb bs pl rows n bo arr tx log builder msg fence first
P2 K88 KB Order G3 D3 B3(fun a _ Outside _=>M3 a Outside))as P4.
exact(Yfag x4 x5 ws item kb bs pl rows n bo arr tx log builder msg fence first
P4 K88 KB Order G5 D5 B5(fun a _ _=>M5 a)). }
assert(S5:sinv x5).
{ destruct S4 as(Ma&Ra&Ga&La).
split;[split;[exact C5|change(memaddrs z5=ordinaryDomain);rewrite D5;exact(proj2 Ma)]|].
split;[exact(YhH z5 x5 _ _ _ _ _ _ _ _ _ _ _ _(R5f bs pl rows n bo arr tx log builder msg fence first eq_refl Order
(YhH x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl))eq_refl eq_refl eq_refl eq_refl)|].
split;[change(FLOOKUP(globals z5)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z5)sk_key=Some(ValWord(YE bs)));rewrite G5;exact Ga|].
apply(links_keep x4 x5 La);intros a Lc;change(memory z5 a=memory x4 a);apply M5;right.
destruct(link_bounds _ Lc)as(T&_);destruct Order;lia. }
assert(Q5:cold x5).
{ destruct S4 as(Ma&Ra&Ga&La);destruct Q4 as(fl&a&b&Car&Fl&Ka&Kb2).
destruct(YdD3(set_locals ls5(dec_clock x4))z5 bs pl rows n bo arr tx log builder msg fence first ev fl a b
(YhH x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)
(Yit x4(set_locals ls5(dec_clock x4))fl ev a b eq_refl Car)La Fr Order D5 B5 M5)as(Car5&_).
exists fl,a,b;split;[exact(Yit z5 x5 fl ev a b eq_refl Car5)|].
split;[exact Fl|split;[exact Ka|exact Kb2]]. }
apply YeD in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[snc E0 Hc Hg| |].
{ apply YFo in L;destruct L as[[E0 _]|(w&_&L)];[snc E0 Hc Hg|];destruct(negb _).
- destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg.
- apply YeD in L;destruct L as[[E0 _]|[L|(x7&E7&L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg|].
destruct(YeXe x5 x7 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))E7)as(G7&D7&B7&C7&_&M7).
destruct(call_leaf _ _ _ _ _ L)as(Leaf& ->).
split.
2:{ split;[rewrite Leaf in Hc;destruct Hc as[<- _];discriminate|].
intros _.
refine(cold_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 D7 B7 _ _ _).
- intros a Na;apply M7;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
refine(sinv_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C7;exact(proj1(proj1 S5)))G7 D7 B7 _ _ _).
+intros a Na;apply M7;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
assert(S6:sinv x6/\forwards h x6).
{ destruct(if_none _ _ _ _ _ E6)as[E|E].
- destruct(YeXe x5 x6 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))E)as(G6&D6&B6&C6&_&M6).
split.
2:{ intros ws item Start.
apply(Yfaf x6 ws item kb bs pl rows n bo arr tx log builder msg fence first).
refine(Yfag x5 x6 ws item kb bs pl rows n bo arr tx log builder msg fence first
(P5 ws item Start)K88 KB Order G6 D6 B6 _).
intros a Low _ _;apply M6;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
refine(sinv_step x5 x6(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C6;exact(proj1(proj1 S5)))G6 D6 B6 _ _ _).
+intros a Na;apply M6;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- destruct(seq_none _ _ _ _ E)as(m&Em&Ew).
destruct(YeXe x5 m _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))Em)as(Gm&Dm&Bm&Cm&_&Mm).
assert(Qm:cold m).
{ refine(cold_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 Dm Bm _ _ _).
- intros a Na;apply Mm;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
assert(Sm:sinv m).
{
refine(sinv_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite Cm;exact(proj1(proj1 S5)))Gm Dm Bm _ _ _).
+intros a Na;apply Mm;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
destruct(wsk_sinv m x6 Sm Qm Ew)as(S&Forward).
split;[exact S|].
intros ws item Start;apply(Forward ws item).
refine(Yfag x5 m ws item kb bs pl rows n bo arr tx log builder msg fence first
(P5 ws item Start)K88 KB Order Gm Dm Bm _).
intros a Low _ _;apply Mm;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
apply YgU in L;destruct L as[[E0 ->]|(b8&ls8&rt8&v8&z8&_&_&_&_&L)];[split;[exact(proj1 S6)|split;[intros _;exact(proj2 S6)|rewrite E0 in Hc;destruct Hc as[<- _];discriminate]]|].
exfalso;destruct Hg as[->| ->];refine(YmZ _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
Qed.
Theorem YfiJ(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YN q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y/\(g=strlit "get_storage" ->forwards h y).
Proof.
intros L H G;destruct(YfiI y q g args L H G)as(S&C&_);exact(conj S C).
Qed.
Theorem sload_calls(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YN q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y.
Proof. intros L H G;exact(proj1(YfiJ y q g args L H G)). Qed.
End Sload.
End QbHi.

Module QbHj.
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
Import QN Qap Qb8 Qpd QbM Qcg.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaI Qb8R QhE QY QBM QmF Qbz Qb9 Qad QaA Qas QajE.

Import QT Qvz QAT FirstDirectRows QdH Qaz Qa8 Qby Qaq Qae Qbs QQ Qa2 Qao.
Import ListNotations.

Import QbHi.

Lemma YZp {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b:
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
QbHi.cold ev kb s.
Proof.
intros((hp&old&fresh&warm&Ptr&_&Limit&_&_&_&_&_&_&_&_&_&W&Group&_)
& (bound&R) &L)Lo Hi.
destruct(YTG s hp bound ev msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
assert(Clear:forall r,List.In r[a;b] ->Yav(fun c l=>c=kb/\l=32)r).
{ intros r In base len c width[-> ->]Seg.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;split;reflexivity. }
pose proof(proj2(proj1 Group r(in_or_app _ _ _(or_intror In)))_ _ _ _ Own Seg)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia. }
exists hp,a,b;split.
- destruct R as(Pa&Pb&Wa&Wb&_&_&Rest);exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ta(conj Tb Rest)))))).
- split;[exact Limit|split;[exact(Clear a(or_introl eq_refl))|exact(Clear b(or_intror(or_introl eq_refl)))]].
Qed.

Theorem YfiK {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b q g args:
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
lreach(Yh guestFn_op_sload)h q y ->YN q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->
sinv bs pl rows n bo arr tx log builder msg fence first ev y.
Proof.
intros M R Ev Fr Kb Lo Hi Sk Order.
pose proof(YZp h bs pl rows n bo arr tx log builder msg fence first ev kb a b R Lo Hi)as Ready.
exact(sload_calls h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 R)Ev Fr(proj2(proj2 R))
Kb Lo Hi Sk Order Ready y q g args).
Qed.
End QbHj.

Module QbHk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import QbEf Qvz Qay Qamn QaD.
Import ListNotations.


Import list.
Import QFs Qfb Qb3 Qg7 Qa3 QZ Qap QMa Qxf QDf Qoo QAT QnA Ql4 QU Qbc QY.
Local Example transient_globals:
forallb(fun k=>call_global_check k(enabled(YFd k))(Yh guestFn_set_transient_storage))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfiL {F}(x z:state 64 F)args b ls rt r:
code x=Yi ->QJ.entry_call x(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C En Run k In.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXk)as ->.
exact(YbG k _(@YmP F k)_(proj1(forallb_forall _ _)transient_globals k In)
(set_locals ls(dec_clock x))z r C Run).
Qed.

Lemma YfiM {F}(e x z:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->YhB e x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
YhB e z ev rec.
Proof.
intros Fr Gap Meter Keys Words.
pose proof(proj1(proj1 Meter))as Live.
pose proof(YcD x ev rec Live)as Low.
apply(YpN e x z ev rec Meter).
- exact(YJf x z ev rec Fr Gap Keys(fun a H=>Words a(N.le_trans _ _ _ Low H))Live).
- intros i I;unfold Yj;apply Words.
destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YwS {F} fn(e x z:state 64 F)q args p ls rt r kb:
List.In fn YGH ->code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
lreach(Yh fn)e q x ->YN q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->globals z=globals x/\YdH x z(w2n kb)32.
Proof.
intros In C Kb Fit R Here En Run Flow.
assert(Cu:code x=Yi)by exact(Yc2 _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&A&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YdP7 fn e x q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=Yi)by exact Cu.
assert(Quiet:YeH(strlit "u256_to_be32")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ Cu Quiet En Run Flow)as(rv& ->).
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Out:Ya entry YOA kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdP4 entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Run)as(Gl&W).
exact(conj Gl W).
Qed.
End QbHk.

Module QbHl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import QbEf Qvz Qay Qamn QaD.
Import ListNotations.


Import QbEg QdI Qae Qmy Qh3 Qbg Qad QbJ Qaw QaB QtB QdZ Qzw Qag.
Import lemmas.

Lemma YfiN {F}(e s t:state 64 F)g yes no ret:
lreach Yz4 e(Seq(If g yes panLang.Skip)no)s ->
evaluate(Seq(If g yes panLang.Skip)no,s)=(Some(panSem.Return ret),t) ->
(lreach Yz4 e yes s/\ evaluate(yes,s)=(Some(panSem.Return ret),t)) \/
(lreach Yz4 e no s/\ evaluate(no,s)=(Some(panSem.Return ret),t)) \/
(exists u,evaluate(yes,s)=(None,u)).
Proof.
intros L Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g yes panLang.Skip,s))as[[r|]u]eqn:I in Run.
- injection Run as -> ->;left.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ L(l_seql _ _ _))(l_branch g yes panLang.Skip s w G))as Ly.
destruct(negb _)in I,Ly;[auto|rewrite evaluate_eqn in I;discriminate].
- right;pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ I))as Ln.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb _)in I;[right;now exists u|rewrite evaluate_eqn in I;injection I as<-;auto].
Qed.

Theorem YfiO {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(Yz4,e)=(Some(panSem.Return ret),t) ->
forall a,scratchStart<=w2n a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run a High.
pose proof(YfaK e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite YEN in Hi;lia).
cbn[Yz4 Yh guestFn_set_transient_storage body]in Run.
destruct(Ywr Yz4 e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh3.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXa)as ->.
destruct(Yjp(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbQ 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror(N.le_trans _ _ _ Fit High))). }
rewrite<-Same.
destruct(YfiN _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey a High).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdT(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&_).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
rewrite(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest a High).
destruct(Y8r _ _ _ _ E5)as(_&_&_&Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnF in D.
injection D as<-;injection E as<-;apply YXF.
change(w2n h+8*4<=w2n a);rewrite YEN in Lim;change scratchStart with 2952790016 in High;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbHl.

Module QbHm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbHl QAT Qap Qh3 QvN.

Theorem YfiP {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->
forall a,scratchStart<=w2n a ->memory t a=memory y a.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(YeXj h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QvN.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXk)as ->.
exact(YfiO _ t bs pl rows n bo arr tx log builder msg fence first ret
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run).
Qed.
End QbHm.

Module QbHn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QbHl QAT Qap Qh3 QvN.


Import QbHk QbHm QMa Qxf QDf QdP QhT QbBf Qbg QCY Qoo Qag Qbq.

Import QJs Qj8 QgA Qfb Qeo QZ QFs.

Lemma YfiQ {F}(h x z:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->
Ydw h x ev rec/\YhB h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
Ydw h z ev rec/\YhB h z ev rec.
Proof.
intros Fr Gap((Live&Obs) &Meter)Keys Words.
pose proof(YfiM h x z ev rec Fr Gap Meter Keys Words)as End.
split;[split;[exact(proj1(proj1 End))|]|exact End].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(YcD x ev rec Live)as Floor.
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Definition YKl f:=YtO f||arithmetic_reader 8 f||
bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "set_transient_storage").
Example tstore_checked:YeR Ysu YKl(Yh guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfiR {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
Yh4 h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Ydw h t ev rec/\YhB h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfJd(Yh guestFn_op_tstore)h(fun x=>Ydw h x ev rec/\YhB h x ev rec)
(fun x y H _ _ W=>conj(Yrf h x y ev rec H(proj1 W))(YmL h x y ev rec H(proj2 W)))YKl _ M tstore_checked r t
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKl in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytg;intros x b ls rt o z At(Bank&Meter)En Body Flow.
exact(conj(Yj7 _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow)
(Yfgz _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbQ 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(conj(Yrf h x z ev rec D(proj1 W))(YmL h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(YwS guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YfiQ h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YfiQ h x z ev rec Fr Gap W).
+exact(YfiL x z args b ls rt o(Yc2 _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfiP h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QbHn.

Module QbHo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qeo Qbg Qxf QMa QDf QbHY QbHj QbEh QbHZ QbEi QbHk QbHn QJs QbBf QY QT Qah Qa3 Qj8 Qfb FirstDirectRows Qb98 Qvz QZ Qap QFs Qh3 QaU Qoo QdH QQ Qa8 QCY Qe8 Qg7 QdW Qao QJ QdP QhT QN Qa2 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YFd k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfiS {F}(h x z:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->
Ydw h x ev rec/\YhB h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,w2n rec<=w2n a ->memory z a=memory x a) ->
Ydw h z ev rec/\YhB h z ev rec.
Proof.
intros Fr Gap((Live&Obs) &Meter)Keys Words.
pose proof(YJf x z ev rec Fr Gap Keys Words Live)as End.
split.
- split;[exact End|].
intros a A;rewrite Words;[exact(Obs a A)|].
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- apply(YpN h x z ev rec Meter End).
intros i I;unfold Yj;apply Words.
destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition YMK f:=YtO f||arithmetic_reader 8 f||
bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").
Example sload_checked:YeR Ysu YMK(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example read_globals:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
(List.forallb(Qah.entry_ok k Yf5O)(functions guestAst) &&
Qah.keeps_key k Yf5O Yfv))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfiT {F}(x z:state 64 F)r:
code x=Yi ->evaluate(Yfv,x)=(r,z) ->
FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run Scratch k In.
pose proof(proj1(List.forallb_forall _ _)read_globals k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;now subst k.
- apply andb_true_iff in G as[A B].
exact(Qah.Yap k Yf5O A(Yfv,x)C B r z Run).
Qed.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Definition YOI {F}(h:state 64 F)(rec:word 64)bs pl rows n bo arr tx log builder msg fence first ev:=
forall site x args b ls rt z v,
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
sinv bs pl rows n bo arr tx log builder msg fence first ev x ->
Ydw h x ev rec ->
YfhW(set_locals ls(dec_clock x))(w2n rec).

Theorem YfiU {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->
YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
Yh4 h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
Ydw h t ev rec/\YhB h t ev rec/\
(forall q x,lreach(Yh guestFn_op_sload)h q x ->Ydw h x ev rec).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
set(P:=fun x=>Ydw h x ev rec/\YhB h x ev rec).
assert(Move:forall x y,Qag.Yy y=Qag.Yy x ->P x ->P y).
{ intros x y H W;exact(conj(Yrf h x y ev rec H(proj1 W))(YmL h x y ev rec H(proj2 W))). }
assert(Init:P h)by(exact(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))).
assert(Calls:forall site f args,YMK f=true ->YN site f args ->
Yhx(Yh guestFn_op_sload)h P site f args).
2:{ assert(End:P t).
{ refine(YfJd(Yh guestFn_op_sload)h P
(fun x y H _ _=>Move x y H)YMK Calls M sload_checked r t Init Run _).
destruct r;exact Good||contradiction. }
split;[exact(proj1 End)|split;[exact(proj2 End)|]].
intros q x L;exact(proj1(YdiC _ h P Move(proj1 M)YMK Calls q x sload_checked Init L)). }
intros site f args Ch Here.
unfold YMK in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytg;intros x b ls rt o z At(Bank&Meter)En Body Flow.
exact(conj(Yj7 _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow)
(Yfgz _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbQ 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(conj(Yrf h x z ev rec D(proj1 W))(YmL h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(YwS guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YfiQ h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G&_&_&_&Words&_).
apply(YfiQ h x z ev rec Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+destruct(YfiK h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YhH x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
apply(YfiQ h x z ev rec Fr Gap W).
-- intros k In;exact(YbG k _(@YmP F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- exact(YfaN(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body).
*pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfhN(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YfiS h x z ev rec Fr Gap W).
-- exact(YfiT(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfaR(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(YcD x ev rec(proj1(proj1 W)))
(YfhX(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)
Mx R' K Order(YcD x ev rec(proj1(proj1 W)))H)Body).
Qed.

Theorem YfiV {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->
YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
Yh4 h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
Ydw h t ev rec/\YhB h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
destruct(YfiU h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(Bank&Meter&_).
exact(conj Bank Meter).
Qed.
End QbHo.

Module QbHp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QQm QazO QazN Qxw QOX QLV Qas Qaq Qd5 Qbj Qoh Qcp QeP QiH QrX QaI QkU QaC QQ Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QazM Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Q5G Qaf ProtectedGlobal QrX.
Import FirstDirectRows QcR QQz QGX.
Import Qxw QOX QazN Qaa Qb0G Qb8z Qb90 Qb0F QsG QmC QdP QlH QaAW QaAV Qo9 Qae QtB QDT Qbq Qay Qe8.
Import combin.
Local Opaque Yi guestAst evaluate.
 
Definition mq {F}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(x:state 64 F):Prop:=
(forall a,Fp a->memory x a=m0 a) /\exists h,Yo x h/\aligned 3 h/\w2n h0<=w2n h<=w2n Yz.
 
Definition YfiW(p:prog 64):bool:=match p with
|Assign Global k _=>negb(bool_decide(k=strlit "heap_ptr"))
|panLang.Store _ _=>true|StoreByte _ _=>true|panLang.Return _=>true|Raise _ _=>true|_=>false end.








 




Lemma standalone_no_return {F}(x z:state 64 F)g a v:evaluate(panLang.Call(Some(None,None))g a,x)<>(Some(panSem.Return v),z).
Proof. intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;try discriminate E. Qed.




Section MF.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.


 
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.


Theorem YfiX site args:YcE root start Q site(strlit "alloc")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct create_facts as(Qa&_&Dal).
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- pose proof En as(vs&Args&Lk&_).
unfold lookup_code in Lk;rewrite(proj1 M),Dal in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection Lk as<- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct y as[[w]| |];cbn in Sh;try discriminate Sh.
set(e:=set_locals(FEMPTY|++ZIP(MAP fst[(strlit "n",One)],[ValWord w]))(dec_clock s))in Run.
assert(Hn:Ya e(strlit "n")w)by(unfold e,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdT e t w v(proj1 M)Hn Run)as(hp&Hp&Room&Upper&_&Mt&Gt).
destruct Live as(K&h&H&A&B).
assert(Ee:FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by reflexivity.
rewrite Ee in Hp;change(Yo s hp)in Hp;pose proof(Yc0 s h hp H Hp)as ->.
split;[intros a Fa;rewrite Mt;exact(K a Fa)|exists(Yab h w);split;[|split;[unfold Yab;apply aligned_align|pose proof(Room(proj2 B));split;[lia|exact Upper]]]].
unfold Yo;rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)].
- subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock s))(proj1 M)(YrU s _ args _ ls rt(proj1 M)En Qa)_ _ Run exn eq_refl).
Qed.
Theorem YfiY site args:YcE root start Q site(strlit "trap_with")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(YDz s _ args p ls rt(proj1 M)En)as Eb.
assert(Bd:Ynw(strlit "trap_with")=Yh guestFn_trap_with)by(vm_compute;reflexivity).
rewrite Bd in Eb;subst p.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- exfalso;exact(YOS _ _ _ Run).
- subst tag;exfalso;exact(YbUb(set_locals ls(dec_clock s))t exn(proj1 M)Run).
Qed.
Hypothesis RelP:forall site a x p ls rt,reached root start site x ->YN site(strlit "heap_release")a ->Q x ->
QJ.entry_call x(strlit "heap_release")a p ls rt ->
forall w,Ya(set_locals ls(dec_clock x))(strlit "m")w ->aligned 3 w/\w2n h0<=w2n w<=w2n Yz.


 




 




 


End MF.
End QbHp.

Module QbHq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QQm QazO QazN Qxw QOX QLV Qas Qaq Qd5 Qbj Qoh Qcp QeP QiH QrX QaI QkU QaC QQ Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QazM Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Q5G Qaf ProtectedGlobal QrX.
Import FirstDirectRows QcR QQz QGX.
Import Qxw QOX QazN Qaa Qb0G Qb8z Qb90 Qb0F QsG QmC QdP QlH QaAW QaAV Qo9 Qae QtB QDT Qbq Qay Qe8 QbHp Qan8 QaB Qhw.
Import combin.
Local Opaque Yi guestAst evaluate.
Definition leaf_shape:prog 64:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")])
(DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")[panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]);Var Local(strlit "h")]
(Seq(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])(panLang.Return(Var Local(strlit "r"))))))).
Definition wsB0:=gallow["alloc";"trap_with"].
Example leaf_facts:Ynw(strlit "ws_account_leaf")=leaf_shape/\Ynw(strlit "heap_mark")=panLang.Return(Var Global(strlit "heap_ptr")) /\
Ynw(strlit "heap_release")=Yh guestFn_heap_release/\
FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)) /\
YeH(strlit "ws_account_leaf")=true/\
YEy(effect_function2 YfiW wsB0 6)(strlit "keccak256")=true/\YEy(effect_function2 YfiW wsB0 6)(strlit "trie_lookup")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw effect_function2.
 


Lemma mark_run {F}(x z:state 64 F)b ls rt v:code x=Yi ->QJ.entry_call x(strlit "heap_mark")[]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
FLOOKUP(globals x)(strlit "heap_ptr")=Some v/\Yy z=Yy x.
Proof.
intros C En Run;destruct leaf_facts as(_&Bm&_).
pose proof(YDz x _ _ b ls rt C En)as Eb;rewrite Bm in Eb;subst b.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval lookup_kvar]in Run.
destruct(FLOOKUP(globals _)_)as[g|]eqn:G in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as -> <-|discriminate Run].
split;[exact G|reflexivity].
Qed.
Section Leaf.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.
Lemma W0 site f args:wsB0 f=true ->YN site f args ->YcE root start Q site f args.
Proof.
intros Bf Hc;unfold wsB0,gallow in Bf;simpl in Bf.
repeat(apply orb_true_iff in Bf as[Bf|Bf];[apply bool_decide_spec in Bf;subst f|]);try discriminate Bf.
- exact(YfiX Fp m0 h0 root start Ms site args).
- exact(YfiY Fp m0 h0 root start Ms site args).
Qed.
 


End Leaf.
End QbHq.

Module QbHr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QQm QazO QazN Qxw QOX QLV Qas Qaq Qd5 Qbj Qoh Qcp QeP QiH QrX QaI QkU QaC QQ Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QazM Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Q5G Qaf ProtectedGlobal QrX.
Import FirstDirectRows QcR QQz QGX.
Import Qxw QOX QazN Qaa Qb0G Qb8z Qb90 Qb0F QsG QmC QdP QlH QaAW QaAV Qo9 Qae QDT Qbq Qay Qe8 QbHp Qit Qan8 QaB QtB QiH QzD.
Local Opaque Yi guestAst evaluate.
 
Lemma YfiZ {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YrL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->Yo s hp ->
Yec5 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n hp.
Proof.
intros Before After Live H Fp.
pose proof Live as(rn&prior&L&N&Cap&D&Tg&R&O&E&Cv).
pose proof R as(hq&old&fresh&warm&Lay).
pose proof Lay as(Hq&Al&Lim&BsTx&TxF&FM&MF&FH&_).
pose proof(Yc0 s hp hq H Hq)as Eq;subst hq.
destruct Fp as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]];[unfold YB in C;lia..|].
unfold YB in C.
destruct Lr as[(hp' &o' &f' &w' &L' &Lay' &Ie&I)|[(hp' &off&H' &Io&Gc&Tr)|(hp' &outer&rws&Dir&Ir)]].
- pose proof Lay' as(H'' &_);pose proof(Yc0 s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' &_).
destruct(proj1(proj1 Gr' r I))as(Bq&Wq&Wide&Rep).
destruct(YcA s hp _ _ _ _ Rep Bq Wide b len Sg)as(_&_&B3);lia.
- pose proof(Yc0 s hp hp' H H')as Eq;subst hp'.
pose proof(YiI s hp r b len Tr Sg);lia.
- pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Yc0 s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO&_&Rows&_).
destruct Ir as[->|I];[pose proof(YiI s hp outer b len TrO Sg);lia|].
pose proof(YiI s hp r b len(proj1(Rows r I))Sg);lia.
Qed.
 
Lemma stores_above ws:forall(dst:word 64)m m' y,mem_stores dst ws ordinaryDomain m=Some m' ->w2n y+8<=w2n dst ->misses_words y dst ws.
Proof.
induction ws as[|w ws IH];intros dst m m' y E Ab;cbn[mem_stores misses_words]in*;[exact Logic.I|].
unfold mem_store in E;destruct(classical_dec _)as[Dd|];[|discriminate E].
destruct(YB5 dst Dd)as(Lo&Hi);change heapEnd with 33806089704 in Hi.
split;[intro Eq;subst y;lia|].
apply(IH _ _ _ y E).
assert(W:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64).
rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
rewrite W;lia.
Qed.
Lemma Yfia {F}(x z:state 64 F)de dv:evaluate(panLang.Store de dv,x)=(None,z) ->memaddrs x=ordinaryDomain ->
locals z=locals x/\globals z=globals x/\memaddrs z=memaddrs x/\be z=be x/\
forall y,(forall dst,eval x de=Some(ValWord dst) ->w2n y+8<=w2n dst) ->memory z y=memory x y.
Proof.
intros E Dm;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x de)as[vv|]eqn:De;[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl as[dst].
destruct(eval x dv)as[v|]eqn:Dv;[|discriminate E].
destruct(mem_stores _ _ _ _)as[m|]eqn:Ms;[|discriminate E];injection E as<-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
intros y Ab;cbn[set_memory memory].
rewrite Dm in Ms;exact(YB3 y dst _ _ _ _(stores_above _ dst _ _ y Ms(Ab dst eq_refl))Ms).
Qed.




Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.


 
End QbHr.

Module QbHs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QQm QazO QazN Qxw QOX QLV Qas Qaq Qd5 Qbj Qoh Qcp QeP QiH QrX QaI QkU QaC QQ Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QazM Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Q5G Qaf ProtectedGlobal QrX.
Import FirstDirectRows QcR QQz QGX.
Import Qxw QOX QazN Qaa Qb0G Qb8z Qb90 Qb0F QsG QmC QdP QlH QaAW QaAV Qo9 Qae QtB QDT Qbq Qay Qe8 QbHp QbHq.
Local Opaque Yi guestAst evaluate.












Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw effect_function2.
Section Ws.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 




End Ws.
Section Upgrade.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 






 


End Upgrade.
End QbHs.

Module QbHt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QEy Qmy QN QQ Qa2 QJ Qao QU QaI Qth QgO QAE QaC Qae Qaw Qex Qbc Qa1 QiZ QdI QbD Qbg Qag QEE QiX Qjh QjV Qel QtB QdZ QcH Qzw QZ QlH.
Import alignment.

Import Qd5 Qcb Qpc QfE QaO Qex Qan QrX QeV Qii QnA Ql4 Qay Qak QhP Qbc Qbg QEy QKZ Qbd QBn.
Import QB8 QGW QGa QAT QnW Qb8 Qbz QaA Qap QlI Qax Qbv QIz Qzu QN FirstDirectRows QgD QaW QaQ Qar Qa8 Qby QaC.
Open Scope N_scope.
Import QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qbc Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy QZ Qar QgD.
Import QNp QIV QMO Qa2 QaD QHy Qds QKh QJ2 QKz Qab QIN Qw2 QEE Qac QaA QbG Qcl Qbs QaR Qb9.

Import QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 Qah QAS QMw QwK QaB QC6 QMK QzW QHk Qyw QMX QGp QOi Qbb QaH QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth Qag QOH QlP QoX Qkk QaO QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF QQr QCF QED QDy QQy Qjh Qzu QNw QQm QazO QazN Qxw QOX QLV Qas Qaq Qd5 Qbj Qoh Qcp QeP QiH QrX QaI QkU QaC QQ Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QazM Qbg Qe2 QOQ Qbw QaU QQ QbX QkU QaC Qbp Q5G Qaf ProtectedGlobal QrX.
Import FirstDirectRows QcR QQz QGX.
Import Qxw QOX QazN Qaa Qb0G Qb8z Qb90 Qb0F QsG QmC QdP QlH QaAW QaAV Qo9 Qae QtB QDT Qbq Qay Qe8 QbHp Qan8 QaB Qhw.
Import combin.
Import QbHq QbHr QyZ QfE Qex Qbc Qm6 Q94.
Local Opaque Yi guestAst evaluate.
Definition Yfib:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global(strlit "mpt_nib_scratch")].
Definition Yfic:prog 64:=TailCall(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)].
Example lookup_facts:Ynw(strlit "trie_lookup")=Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")Yfib)Yfic/\
FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)) /\
arithmetic_reader 8(strlit "trie_walk")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only YeR Ynw.
 
Lemma Yfid {F}(s t:state 64 F)ret dst:code s=Yi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst) ->
w2n dst+64<=w2n Yz ->
evaluate(Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")Yfib)Yfic,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,w2n dst+64<=w2n a ->memory t a=memory s a.
Proof.
intros C G Lim Run;destruct lookup_facts as(_&Dk&Rw).
pose proof(fun Hf=>YaD _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Fill&Walk).
destruct(call_none _ _ _ _ Fill)as(body&ls&rt&value&mid&Enter&Body& ->).
destruct(Ydh s(strlit "key_to_nibbles")Yfib body ls rt _ _ _ 2%nat(strlit "out")(Var Global(strlit "mpt_nib_scratch"))C Enter Dk eq_refl eq_refl)
as(d& -> &Addr&Dst).
cbn[eval]in Addr;rewrite G in Addr;injection Addr as<-.
destruct(Ydh s(strlit "key_to_nibbles")Yfib _ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))C Enter Dk eq_refl eq_refl)
as(nn&_& [= <-] &Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt Yz);lia).
destruct(YaGP _ mid dst(n2w 32)value Dst Len ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)
as(Globals&Outside).
assert(Cu:code(set_locals(locals s)mid)=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Body)as Cm;cbn[set_locals code]in Cm|-*;exact(eq_trans Cm C). }
unfold Yfic in Walk;rewrite evaluate_eqn in Walk;cbn[evaluate_body]in Walk.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Walk;[|discriminate Walk].
destruct(lookup_code _ _ _)as[[b[ls2 rt2]]|]eqn:Lk in Walk;[|discriminate Walk].
destruct(clock _=?0)eqn:Tick in Walk;[discriminate Walk|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Walk.
assert(En2:QJ.entry_call(set_locals(locals s)mid)(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)]b ls2 rt2)
by(exists vs;auto).
destruct(evaluate(b,set_locals ls2(dec_clock(set_locals(locals s)mid))))as[[r|]z]eqn:E in Walk;[destruct r|];try discriminate Walk.
destruct(negb _)in Walk;[discriminate Walk|].
injection Walk as _<-.
destruct(reader_entry _ z _ _ b ls2 rt2 _ Cu Rw En2 E)as(Mz&Gz&_).
cbn[empty_locals set_locals memory globals]in Mz,Gz|-*.
split;[rewrite Gz;exact Globals|].
intros a Ab;rewrite Mz;apply Outside;right;change(w2n dst+64<=w2n a);lia.
Qed.
Local Transparent Ynw.


Local Opaque Ynw.


 


Import QbHs QxK Qyp QC8 Qav QEI Qag.


Definition no_account:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "leaf")))(Const(n2w 0)))(panLang.Return(Const(n2w 1)))panLang.Skip.


Local Transparent Ynw.


Local Opaque Ynw.
Section WsDirect.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YrL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 




End WsDirect.
End QbHt.

Module QbHu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbHo QbEi QbHa QT Qfb QRu QbHt Qh3 Qj0 QQ QiA Qaf Qao QJ QJ8 Qaa QN Qa2 QG QKJ Qav Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.

Lemma Yfie input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys YIY s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->
forall site x,lreach YIY s site x ->
QJ.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
Yu2 x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(Yn _ _ _ _ _ _ Path(Yac _ _ _ _ L))as Site.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Site))as C.
destruct(Ycwx input ctxt s0 k sys site x D Sys Site)as(bs' &nib&B&N&Bound).
destruct(YGW input ctxt s0 k sys D Sys)as(base&Bg&All).
rewrite G in Bg;injection Bg as<-.
destruct(All _ _ Site)as(Bx&_);rewrite B in Bx;injection Bx as<-.
assert(Fn:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yh guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yfid(set_locals ls(dec_clock x))t v nib C N ltac:(lia)Run)as(_&Keep).
intros a A;change scratchStart with(w2n Yz)in A;exact(Keep a ltac:(lia)).
Qed.


Definition Yfif {F}(x:state 64 F) (floor:N):=
(forall site y args,lreach YIY x site y ->YN site(strlit "rlp_decode_fully")args ->Y8 y) /\
forall site y f args b ls rt z v,
lreach YIY x site y ->YN site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
Yu2 y z floor.

Definition Yfig {F}(h:state 64 F)(rec:word 64):=
forall x z v sp,reached(Yh guestFn_op_sload)h YIY x ->
YlB sp(globals x) ->w2n sp<=w2n rec ->
evaluate(YIY,x)=(Some(panSem.Return v),z) ->
Yfif x(w2n rec).

Theorem Yfih input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->
Yfig h rec ->YOI h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run(Ms&_)Bank.
destruct(proj1(proj2(proj1 Bank)))as(base&cap&top&_&_&Ptr&Bound&_).
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfv,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Ms)En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ L)(QiA.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(Yfhe(set_locals ls(dec_clock s))top(w2n rec)Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(Yn _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena&Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call(or_introl Root)Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_introl Trie))Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_intror Hash))Entry Body).
- intros a A;exact(Yfie input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(Yn _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _(YcD s ev rec(proj1 Bank))A)).
Qed.
End QbHu.

Module QbHv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qiq QbHa QbHu QT Qax Qzu QQ Qai Qcz QfM Qao QJ QaV QJ8 Qaa QN Qa2 QG QKJ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.



Definition YdQZ:=Y1a(strlit "rlp_decode_fully").
Example rlp_excluded:
forallb(YaG YdQZ YlV)(functions guestAst)=true/\
forallb(YaG YdQZ Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition Yfii {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach YIY x site y ->YN site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
Yu2 y z floor.


Theorem Yfij {F}(start h:state 64 F)rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_op_sload)h ->
lower<=clock(snd(evaluate(Yh guestFn_op_sload,h))) ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
(forall x z v sp,reached(Yh guestFn_op_sload)h YIY x ->
YlB sp(globals x) ->w2n sp<=w2n rec ->
evaluate(YIY,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yfii x(w2n rec)) ->
Yfig h rec.
Proof.
intros M Base H Time U P Writers x z v sp At Ptr Low Run.
pose proof(YaO _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
split;[|exact(Writers x z v sp At Ptr Low Run ltac:(lia))].
intros site y args L Here.
pose proof(Yac _ _ _ _ L)as LocalSite.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaO _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:YdQZ site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
refine(YkR YdQZ start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QbHv.

Module QbHw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbHv QbHa QT QbEF Qbu QyN QoL QbE0 Qaf Qao QJ Qaa QN Qa2 QNf QG QKJ QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Local Opaque guestAst.



Theorem Yfik input ctxt s0 k en p s args b ls rt t v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YIY en ->
lreach YIY en p s ->YN p(strlit "keccak256")args ->
QJ.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
Yu2 s t scratchStart.
Proof.
intros D start Origin Lex Here Enter Run addr High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yi)by exact(YP _ _ C0 _ _ Origin).
pose proof(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))as At.
pose proof(Yc2 _ _ _ _ C Lex)as Cs.
pose proof Enter as(vs&Av&_).
destruct(QbE0.entry3 s _ _ _ _ _ args vs b ls rt Cs k_decls Av Enter)as(src&nw&out& -> & -> &_).
assert(W:YeW(Yh guestFn_keccak256)(set_locals ls(dec_clock s))addr).
{ refine(YfXY input ctxt s0 k p s args _ ls rt addr D At Enter _ nw out Av eq_refl eq_refl _ _ High).
- exact(Ydio YIY en s p args 32 eq_refl ltac:(vm_compute;reflexivity)Lex Here _ nw Av eq_refl).
- refine(YdPP(strlit "keccak256")2 YIY en C _ p s args eq_refl Lex Here _ out Av eq_refl).
intros y sh xs tl u Alloc.
destruct(Ydco input ctxt s0 k y sh xs tl u D
(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Alloc)))as(hp&Ptr&Lo&Hi&Al).
exists hp;auto. }
exact(YgR _(set_locals ls(dec_clock s))addr Cs W
(Yh guestFn_keccak256,set_locals ls(dec_clock s))(reached_root _ _)ltac:(vm_compute;reflexivity)_ t Run).
Qed.

Definition Yfil {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach YIY x site y ->YN site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie") ->
QJ.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
Yu2 y z floor.

Theorem Yfim input ctxt s0 k x floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YIY x ->scratchStart<=floor ->
Yfil x floor ->Yfii x floor.
Proof.
intros D start At Low Reads site y f args b ls rt z v L Here[R|[T| ->]]En Run.
- exact(Reads site y f args b ls rt z v L Here(or_introl R)En Run).
- exact(Reads site y f args b ls rt z v L Here(or_intror T)En Run).
- intros a A;exact(Yfik input ctxt s0 k x site y args b ls rt z v D At L Here En Run a(N.le_trans _ _ _ Low A)).
Qed.
End QbHw.

Module QbHx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu QN QJ Qaf Qaa QaM QrR Qkh QVF Qda Qr4 Qdk Qax QiY Qiq Qao QkS.
Open Scope N_scope.
Import QU6 QS7 Qcw Qnc QaF3 Qe3 Qag.
Example witness_outside_arena_writers:
forallb(YaG YSA YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Y2H {F}(en st:state 64 F)cap:
code en=Yi ->Yd7 cap(globals en) ->
reached YaY en after_block_read st ->Yd7 cap(globals st).
Proof.
intros Code Init To.
assert(Prior:Ybq6 en cap 0).
{ intros u sh tail At _;exact(YbqD en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached YaY en p s ->
(Yqc p/\Yd7 cap(globals s)) \/excludes_site YSA YlV p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLO _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbqB en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(Yeq YSA YlV witness_outside_arena_writers _ _ _ _ _ _ C Enter(YbLQ f In)).
+right;exact(YC7 YSA YlV witness_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaT _ _ witness_outside_arena_writers _ st _ st(YP _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.

Theorem Yfin {F}(start after depth st:state 64 F)frame:
code start=Yi ->reached QG.entry_call start YaY depth ->
Yy depth=Yy after ->opened_child_layout after frame ->
reached YaY depth after_block_read st ->
exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168.
Proof.
intros C At Eq(_&_&r&Cr&Gap)To.
destruct(YES start depth C At)as(_&rec&Name&Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as<-.
destruct(Y2H depth st _(YP _ _ C _ _ At)Order To)as(fp&sp&Fp&Sp&Range).
exists sp;split;[exact Sp|lia].
Qed.
End QbHx.

Module QbHy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv Qzs QxK Qsh Qaw Qad Qae QU QcG QbH Qbk QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QCL QcU QcY Qdx Qeq.

Import alignment.

Import extra.

Import Qao Qvn Qu9 QD4 Qa1 QyZ Qex QfE Qcb Qan QZ QgN QaO QgV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QC5 QagR Qko Qj2 Qah QdN.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).

Import QmY QIU QEb Qagd QagS QahC.
Theorem Yfio {F}(s caller:state 64 F)low:
code s=Yi ->YjA(Yks low)s ->reached query s YJN caller ->
exists dst,Ya caller(strlit "h")dst/\low<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
apply(YdW3 query s caller low YJN Qzs.hash_tail(strlit "h")32 hash_site YbpF YbpG);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|vm_compute;reflexivity|reflexivity|vm_compute;discriminate].
Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached query en p s ->
YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaT _ _(proj1 only_lookup_hash)query en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbpH ?p=false=>change(negb(hash_site p)=false)in Good end;
exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem Yfip {F}(en u t:state 64 F)(low:N)ret:
code en=Yi ->YjA(Yks low)en ->
(forall v,reached query en YJN v ->Yb4 v Yc8 Yc7 YG) ->
reached query en Yur u ->
evaluate(Yur,u)=(Some(panSem.Return ret),t) ->
forall a,w2n YG<=w2n a ->w2n a+8<=low ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Yf8 YdKC(fun _=>false)YdKD Decl Parents query en u Yur C eq_refl eq_refl At Mark)
as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply YdW7 in Mat;subst site;cbn[YN]in Here;destruct Here as[_<-].
destruct(Yfio en caller _ C Initial Visit)as(dst&Out&Low&End).
destruct(Layout _ Visit)as(St&Pad&As_&Ap&Rs&Rp).
destruct Enter as(vs&A&L&Tick).
change(extra.OPT_MMAP(eval caller)YbpD=Some vs)in A;cbn[YbpD extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _ C _ _ Visit),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
intros a Floor Pos.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybml entry t Yc8 Yc7 dst 20 ret
(YP _ _ C _ _ Visit)St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia)As_ Ap
ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)
ltac:(pose proof(w2n_lt Yz);lia)Run(YiB a(memory entry a)))end.
- unfold YxW,Yij,Yny;cbn[YiB cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QbHy.

Module QbHz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV.

Import QKO QJv Qpn Qrs QwS QcQ QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc Qt9 QiA Qoa Qki Qkq Qdj QsT Ql6 Qm4 QdM Qlw QeX Qmy QQM QaJT Qjx QkV QaAx QPF Qjc Qej Qec QaH QY QU Qfi QaI Qa5 QJn QcN Qad QcH QtB Qel Qjh QjV QvB QKY Qa2 QdZ Qas QB7 Quu Qzw QN0 QYL QA6 Qa35 Qaw QaZ QgP QoT Qdz QaP Qo9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem Yfiq {F}(s t:state 64 F)tab keys nodes order pos size stride cap free next heap ret:
YeVy s tab keys nodes order pos size stride cap free next heap ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists idx keys' nodes' order' cap',ret=ValWord idx/\Yzx t tab idx size stride keys' nodes' order' pos cap' /\cap<=cap' /\
((keys',nodes',order',cap')=(keys,nodes,order,cap) \/(w2n heap<=w2n keys' /\w2n heap<=w2n nodes' /\w2n heap<=w2n order')).
Proof.
intros(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool)Run.
pose proof Lay as((NL&NR&OR) &KL&KR&PB&SW&S0&S8&S32&S40&S24&S48).
pose proof(w2n_lt tab)as Ht.
assert(Tf:w2n tab+88<=dimword 64)by(pose proof(w2n_lt Yz);lia).
destruct(classic(free=n2w 0))as[F0|Fz].
- subst free;destruct(N.le_gt_cases(w2n next)cap)as[Le|Gt].
+assert(Hd:forall off w,(off,w)=(72,n2w 0) \/(off,w)=(64,next) \/(off,w)=(80,n2w cap) ->memaddrs s(tab+n2w off)%w/\Yj s tab off=panSem.Word w).
{ intros off w Cs;apply Head;tauto. }
assert(Bn:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Le).
destruct(YaZ9 s t tab next(n2w cap)ret T Hd Bn Run)as(-> &_&Fr).
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(YeVx s t _ _ _ _ _ _ _ _ _(YeVw s _ _ _ _ _ _ _ _ next Lay Le Sz)).
*exact(proj1(evaluate_invariants _ _ _ _ Run)).
*intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+destruct(Gr Gt)as(Ub&Pb).
destruct(Yac2 s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> &_).
assert(Sl:YacJ s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(YacL s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl
(conj Gt Ub)Pb SW Sz Run)as(nodes' &order' &L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|split;[lia|right]]].
pose proof L' as((NL' &NR' &OR') &_&_&KL' &KR' &_);lia.
- destruct(Pool Fz)as(frontier&live&rest&Pl&Sep&Fr0&Acc).
destruct(YcTU s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> &_&_&_&_&Fr).
pose proof Pl as(_&_&All&_);inversion All as[|? ? [In0 _]_];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(YeVx s t _ _ _ _ _ _ _ _ _(YeVw s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+exact(proj1(evaluate_invariants _ _ _ _ Run)).
+intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.
Lemma Yfir {F}(e:state 64 F)tab keys nodes order pos size stride cap free next heap vs bd ls rt:
YeVy e tab keys nodes order pos size stride cap free next heap ->
extra.OPT_MMAP(eval e)[Var Local(strlit "t")]=Some vs ->lookup_code(code e)(strlit "htab_new_node")vs=Some(bd,(ls,rt)) ->
bd=Yh guestFn_htab_new_node/\YeVy(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool)Args Lk.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T;rewrite T in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite C,YeW5 in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
split;[reflexivity|].
split;[exact C|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|]].
split;[exact Lay|split;[exact Head|split;[exact Hp|]]].
split;[exact Lo|split;[exact Hi|split;[exact Cap|split;[exact Fit|split;[exact Large|split;[exact Sz|split;[exact Nx|split;[exact Gr|]]]]]]]].
intros Fz;destruct(Pool Fz)as(fr&live&rest& (H72&Nd&All&Links) &Sep&Fr&Acc).
exists fr,live,rest;split;[|exact(conj Sep(conj Fr Acc))].
split;[exact H72|split;[exact Nd|split;[exact All|]]].
exact(YcTT e(set_locals(FEMPTY|++ [(strlit "t",ValWord tab)])(dec_clock e))nodes _ Links(fun _ _=>eq_refl)).
Qed.
Lemma Yfis {F}(s t:state 64 F)de dv q v:evaluate(Seq(panLang.Store de dv)q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(panLang.Store de dv,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Store de dv,s))as[[r|]u]eqn:Es;[|exists u;split;[reflexivity|exact E]].
exfalso;injection E as ->_;rewrite evaluate_eqn in Es;cbn[evaluate_body]in Es.
destruct(eval s de)as[[[w]| |]|];try discriminate Es;destruct(eval s dv);try discriminate Es;destruct(mem_stores _ _ _ _);discriminate Es.
Qed.
Lemma ret_var {F}(s t:state 64 F)k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->
FLOOKUP(locals s)k=Some v/\memory t=memory s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as<- <-;split;reflexivity.
Qed.
Lemma Yfit {F}(s:state 64 F)nk ik nodes i c:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->
eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord(YbO nodes i c)).
Proof. intros Hn Hi;cbn[eval extra.OPT_MMAP];rewrite Hn,Hi;cbn;unfold YbO;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Yfiu {F}(s u:state 64 F)nk ik dv tab nodes order cap i c(y:word 64):
evaluate(panLang.Store(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const(n2w c)])dv,s)=(None,u) ->
FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->(exists x,eval s dv=Some(ValWord x)) ->
YlW tab nodes order cap ->w2n i<=cap ->c<32 ->y=(tab+n2w 40)%w ->
memory u y=memory s y/\locals u=locals s.
Proof.
intros E Hn Hi V Ar I C ->;split;[|exact(proj1(YeWu _ _ _ _ E))].
apply(YeWv s u _ _ _ E);[|exact V].
exists(YbO nodes i(n2w c));split;[exact(Yfit s nk ik nodes i _ Hn Hi)|exact(YeX1 tab nodes order cap 40 i c Ar ltac:(lia)I C)].
Qed.
Theorem Yfiv {F}(c z:state 64 F)tab keys nodes order pos size stride cap free next heap bw v:
YeVy c tab keys nodes order pos size stride cap free next heap ->FLOOKUP(locals c)(strlit "bit")=Some(ValWord bw) ->
evaluate(Yh guestFn_htab_new_internal,c)=(Some(panSem.Return v),z) ->
exists idx nodes' cap',v=ValWord idx/\w2n idx<=cap' /\cap<=cap' /\memory z(tab+n2w 40)%w=Word nodes' /\
w2n nodes'+(cap'+1)*32<=w2n Yz/\((nodes',cap')=(nodes,cap) \/w2n heap<=w2n nodes').
Proof.
intros Rd Bt E;pose proof Rd as(C&T&_);unfold Ya in T.
cbn[Yh guestFn_htab_new_internal body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&bd&ls&rt&val&z1&u&A&Lk&Run&Tail& ->).
destruct(Yfir c _ _ _ _ _ _ _ _ _ _ _ vs bd ls rt Rd A Lk)as(-> &Rd').
destruct(Yfiq _ z1 _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx&keys' &nodes' &order' &cap' & -> &Lay' &Le&Arr).
pose proof Lay' as(Ar' &Ix&_&_&_&_&_&_&_&S40&_&_).
set(s1:=set_var(strlit "n")(ValWord idx)(set_locals(locals c)z1))in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(vn&u2&Evn&Run2&Zu).
assert(Ts1:FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab))by(unfold s1;lk;exact T).
pose proof(tab_ld s1 tab _ vn Ts1 Evn)as Vn;change(memory s1)with(memory z1)in Vn;unfold Yan,Yj in S40;rewrite(proj2 S40)in Vn;subst vn.
set(s2:=set_var(strlit "nodes")(Val(Word nodes'))s1)in Run2.
assert(Ln:FLOOKUP(locals s2)(strlit "nodes")=Some(ValWord nodes'))by(unfold s2;lk;reflexivity).
assert(Li:FLOOKUP(locals s2)(strlit "n")=Some(ValWord idx))by(unfold s2,s1;lk;reflexivity).
assert(Lb:FLOOKUP(locals s2)(strlit "bit")=Some(ValWord bw))by(unfold s2,s1;lk;exact Bt).
pose proof Ar' as(_&NR&OrderFit).
destruct(Yfis _ _ _ _ _ _ Run2)as(s3&E3&Run3).
destruct(Yfiu _ _ _ _ _ _ _ _ _ _ _ _ E3 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M3&L3).
destruct(Yfis _ _ _ _ _ _ Run3)as(s4&E4&Run4).
rewrite<-L3 in Ln,Li,Lb.
destruct(Yfiu _ _ _ _ _ _ _ _ _ _ _ _ E4 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M4&L4).
destruct(Yfis _ _ _ _ _ _ Run4)as(s5&E5&Run5).
rewrite<-L4 in Ln,Li,Lb.
destruct(Yfiu _ _ _ _ _ _ _ _ _ _ _ _ E5 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M5&L5).
destruct(Yfis _ _ _ _ _ _ Run5)as(s6&E6&Run6).
rewrite<-L5 in Ln,Li,Lb.
destruct(Yfiu _ _ _ _ _ _ _ _ _ _ _ _ E6 Ln Li ltac:(exists bw;cbn[eval];exact Lb)Ar' Ix ltac:(lia)eq_refl)as(M6&L6).
rewrite<-L6 in Ln,Li,Lb.
destruct(ret_var _ _ _ _ Run6)as(Rv&Mu);rewrite Li in Rv;injection Rv as<-.
exists idx,nodes',cap';split;[reflexivity|split;[exact Ix|split;[exact Le|split]]].
- unfold YcQ;cbn[set_locals memory];rewrite Zu;cbn[set_locals memory];rewrite Mu,M6,M5,M4,M3;exact(proj2 S40).
- split;[lia|].
destruct Arr as[Eq|(_&Hn&_)];[left;injection Eq as _ ->_ ->;reflexivity|right;exact Hn].
Qed.
Lemma guardA {F}(s t:state 64 F)k A:
evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))A panLang.Skip,s)=(None,t) ->ends_path A=true ->
t=s/\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E Ep;split;[exact(YeWg s t _ A Ep E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
exact(Y62 A Ep s t E).
Qed.
Lemma Yfiw:FLOOKUP Yi(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(Yh guestFn_htab_first_diff,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yfix {F}(y:state 64 F)k ex m b ls rt:code y=Yi ->
QJ.entry_call y(strlit "htab_first_diff")[Var Local k;ex;Var Local m]b ls rt ->
b=Yh guestFn_htab_first_diff/\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "key_len")=FLOOKUP(locals y)m.
Proof.
intros C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,Yfiw in Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval y(Var Local k))as[v0|];[|discriminate Args];destruct(eval y ex)as[v1|];[|discriminate Args];
destruct(eval y(Var Local m))as[v2|]eqn:E2;[|discriminate Args];cbn in Args;injection Args as<-.
destruct(_&&_)%bool in Lk;[injection Lk as<- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;cbn[eval]in E2;rewrite E2;reflexivity].
Qed.
Lemma Yfiy:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yfiz {F}(y:state 64 F)b ls rt:code y=Yi ->
QJ.entry_call y(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]b ls rt ->
b=Yh guestFn_htab_new_internal/\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "bit")=FLOOKUP(locals y)(strlit "d") /\
FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,Yfiy in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "d"))as[v1|];[|discriminate Args];
cbn in Args;injection Args as<-.
destruct(_&&_)%bool in Lk;[injection Lk as<- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity].
Qed.
Lemma assign_eval {F}(s t:state 64 F)k ex:evaluate(Assign Local k ex,s)=(None,t) ->exists v,eval s ex=Some v/\t=set_var k v s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as<-;exists v;split;reflexivity.
Qed.
Definition not_store(q:prog 64):bool:=match q with panLang.Store _ _=>false|_=>true end.
Lemma Yfj0 {F} t(s:state 64 F)de dv y:forallb not_store(subs t)=true ->lreach t s(panLang.Store de dv)y ->False.
Proof. intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;discriminate K. Qed.
Lemma Yfj1 {F}(s:state 64 F)jk nodes0 nodes' j c cap0 cap'(a dst hp:word 64):
FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes') ->FLOOKUP(locals s)jk=Some(ValWord j) ->w2n j<=cap' ->
eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local jk;panLang.Const(n2w 32)];panLang.Const(n2w c)])=Some(ValWord dst) ->c<=24 ->
w2n nodes'+(cap'+1)*32<=w2n Yz ->(w2n a+8<=w2n hp \/w2n Yz<=w2n a) ->
((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/w2n hp<=w2n nodes') ->a<>dst.
Proof.
intros Hn Hj J D C Fit Ah Cs;rewrite(YeWp s _ _ nodes' j _ dst Hn Hj D).
assert(Cw:w2n(n2w c:word 64)<=24)by(rewrite w2n_n2w,N.mod_small;[exact C|change(dimword 64)with 18446744073709551616;lia]).
pose proof(w2n_lt Yz)as Limit;destruct Ah as[Ah|Above].
2:{ intro Eq;apply(f_equal w2n)in Eq;rewrite Yq7 with(cap:=cap')in Eq by lia;lia. }
destruct(YeW7 a nodes0 nodes' j(n2w c)cap0 cap'(w2n hp)ltac:(lia)J Cw Ah Cs)as[Lo|Hi];intro Q;subst a;lia.
Qed.
Lemma Yfj2 {F}(s:state 64 F)tab ns i dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord i) ->
memaddrs s(tab+n2w 40)%w ->memory s(tab+n2w 40)%w=Word ns ->
eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])=Some(ValWord dst) ->
dst=YbO ns i(n2w 8).
Proof.
intros Lt Li Dm Mm E;cbn[eval extra.OPT_MMAP]in E;rewrite Lt,Li in E;cbn in E.
rewrite(proj1 WORD_ADD_0)in E;unfold mem_load,mem_load_f in E;cbn in E.
destruct(classical_dec _)as[_|N];[|contradiction].
rewrite Mm in E;cbn in E;injection E as<-;unfold YbO;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Yfj3 {F}(s t:state 64 F)nodes bits live tag:memory t=memory s ->memaddrs t=memaddrs s ->
YqV s nodes bits live tag ->YqV t nodes bits live tag.
Proof. intros M D;unfold YqV,YkI,Yfq;rewrite M,D;exact id. Qed.
Lemma Yfj4 {F}(s t:state 64 F)k:evaluate(Yr2,s)=(None,t) ->walk_preserves k Yr2=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k/\Yl t=Yl s.
Proof.
intros E W;destruct(Y8D k Yr2 W s t None E)as(Obs&_);specialize(Obs I).
unfold YacM in Obs;split;[exact(f_equal snd Obs)|exact(f_equal fst Obs)].
Qed.
Ltac nfin L Ln Lj J D Fit Ah Cs:=destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);exact(Yfj1 _ _ _ _ _ _ _ _ _ _ _ Ln Lj J D ltac:(lia)Fit Ah Cs).
Theorem Yfj5 {F}(e x:state 64 F)hp r(a:word 64)de dv dst:
YK7 e hp r ->sok(params(strlit "htab_set"))e ->(w2n a+8<=w2n hp \/w2n Yz<=w2n a) ->
YeWk a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcZ(table_arrays_at r)) ->
lreach(Yh guestFn_htab_set)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->a<>dst.
Proof.
intros Sr So Ah Ap L Hd D.
pose proof Sr as(M&T&Hpe&_&_&Kw&_&Ct);unfold Ya in T.
destruct(YeWa e hp r Sr)as(pos&next&live0&slots&Rd&Pool&Bal&Nx&C2&Sbb&Al&S8).
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vv&Lv&Sv);destruct(YeVE _ Sv)as(value& ->).
assert(Ce:code e=Yi)by exact(proj1 M).
set(tab:=Yx r)in*;set(ar:=table_arrays_at r)in*.
unfold YYd in Ct;cbv zeta in Ct.
destruct Ct as(_&_&_&_&_&cur&next1&live&slots1&_&_&_&_&_&_&Cases).
set(ns:=array_nodes ar)in*;set(ord:=array_order ar)in*;set(cap:=YcZ ar)in*.
set(size:=Yau r)in*.
cbn[Yh guestFn_htab_set body]in L.
apply YlP in L;destruct L as[[E0 _]|(v1&Ev1&_&L)];[discriminate E0|].
apply YlP in L;destruct L as[[E0 _]|(v2&_&_&L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply YgU in L;destruct L as[[E0 _]|(bd1&ls1&rt1&val1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeWW e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Ce En1 Run1)as(M1&G1&D1&C1).
destruct(YeWt e2 _ _ _ _ Ce En1)as(-> &Tl).
set(c1:=set_locals ls1(dec_clock e2))in*.
assert(Tc1:Ya c1(strlit "t")tab)by(unfold Ya;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply YlP in L;destruct L as[[E0 _]|(v3&_&_&L)];[discriminate E0|].
set(x2:=set_var(strlit "keys")v3 x1)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply YgU in L;destruct L as[[E0 _]|(bdx&lsx&rtx&vx&zx&_&_&_&_&L)];[discriminate E0|].
apply YeD in L;destruct L as[[E0 _]|[L|(x9&_&L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
destruct(guardA _ _ _ _ E3 ltac:(vm_compute;reflexivity))as(-> &NZ).
destruct Cases as[(_&Rk&_)|(Pos&root&tag&RI)].
{ pose proof(YcAe c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x2,x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR&_&_);destruct IR as(Ar&Cc&S0&S24&S40&S48&S56&Tree&Index).
pose proof Tree as(O&Vr&B&Lf).
destruct(Y9M c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i& -> &Li&Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x2,x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Ib:w2n i<=cap)by exact(B i Li).
assert(Lt2:FLOOKUP(locals x2)(strlit "t")=Some(ValWord tab))by(unfold x2,x1,e2;lk;exact T).
assert(Li2:FLOOKUP(locals x2)(strlit "leaf")=Some(ValWord i))by(unfold x2,x1;lk;reflexivity).
apply YgU in L;destruct L as[[E0 _]|(bd4&ls4&rt4&val4&z4&En4&Run4&_&_&L)];[discriminate E0|].
assert(C2x:code x2=Yi)by exact(eq_trans C1 Ce).
destruct(YeWW x2(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C2x En4 Run4)as(M4&G4&D4&C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x2)z4))in L.
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4;lk;exact Lt2).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4;lk;exact Li2).
apply YeD in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply YeD in L;destruct L as[[E0 _]|[L|(x9&_&L)]];[discriminate E0| |nostore L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
unfold Yan,Yj in S40.
assert(Dm:memaddrs x4(tab+n2w 40)%w)by(rewrite Dx4;exact(proj1 S40)).
assert(Mm:memory x4(tab+n2w 40)%w=Word ns)by(rewrite Mx4;exact(proj2 S40)).
rewrite(Yfj2 x4 tab ns i dst Lt4 Li4 Dm Mm D).
apply(YeWy tab ns ord cap a _ Ar Ap);left;exists i,8;split;[exact Ib|split;[lia|reflexivity]]. }
assert(X5:x5=x4).
{ refine(YeWg x4 x5 _(Seq(panLang.Store(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);
Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])(Var Local(strlit "value")))(panLang.Return(panLang.Const(n2w 0))))eq_refl E5). }
subst x5.
assert(V1:v1=ValWord(n2w size)).
{ pose proof(tab_ld e tab _ v1 T Ev1)as V;unfold Yan,Yj in S0;rewrite(proj2 S0)in V;exact V. }
subst v1.
assert(Sz:size<=60)by(destruct Kw as[[H|[H|[H|H]]]|H];rewrite H;lia).
apply YgU in L;destruct L as[[E0 _]|(bd6&ls6&rt6&val6&z6&En6&Run6&_&_&L)];[discriminate E0|].
assert(C4x:code x4=Yi)by exact(eq_trans C4 C2x).
destruct(YeWW x4(strlit "htab_first_diff")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C4x En6 Run6)as(M6&G6&D6&C6).
destruct(Yfix x4 _ _ _ _ _ _ C4x En6)as(-> &Kl).
assert(Kl4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size)))by(unfold x4,x2,x1,e2;lk;reflexivity).
destruct(YabO _ z6 size val6(eq_trans Kl Kl4)ltac:(change(dimword 64)with 18446744073709551616;lia)Run6)as(dw& -> &Dw).
set(x6:=set_var(strlit "d")(ValWord dw)(set_locals(locals x4)z6))in L.
assert(Mx6:memory x6=memory e)by exact(eq_trans M6 Mx4).
assert(Dx6:memaddrs x6=memaddrs e)by exact(eq_trans D6 Dx4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply YlP in L;destruct L as[[E0 _]|(v7&Ev7&_&L)];[discriminate E0|].
pose proof(tab_ld x6 tab _ v7 Lt6 Ev7)as V7;rewrite Mx6 in V7;unfold Yan,Yj in S40;rewrite(proj2 S40)in V7;subst v7.
apply YlP in L;destruct L as[[E0 _]|(v8&Ev8&_&L)];[discriminate E0|].
cbn in Ev8;injection Ev8 as<-.
apply YlP in L;destruct L as[[E0 _]|(v9&Ev9&_&L)];[discriminate E0|].
assert(Lt8:FLOOKUP(locals(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))(strlit "t")=Some(ValWord tab))
by(lk;exact Lt6).
pose proof(tab_ld _ tab _ v9 Lt8 Ev9)as V9;change(memory(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))with(memory x6)in V9.
rewrite Mx6 in V9;unfold Yan,Yj in S56;rewrite(proj2 S56)in V9;subst v9.
set(xl:=set_var(strlit "n")(Val(Word root))(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))in L.
apply YeD in L;destruct L as[[E0 _]|[L|(xw&Ew&L)]];[discriminate E0| |].
{ exfalso;refine(Yfj0 _ _ _ _ _ _ L);vm_compute;reflexivity. }
assert(Ew':evaluate(Yr2,xl)=(None,xw))by(rewrite<-Ew;f_equal;f_equal;vm_compute;reflexivity).
assert(Mxl:memory xl=memory e)by exact Mx6.
assert(Dxl:memaddrs xl=memaddrs e)by exact Dx6.
pose proof(Yfj3 e xl ns _ live tag Mxl Dxl O)as Oxl.
assert(Bits:w2n dw<=w2n(n2w size*n2w 8:word 64)).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Lnl:Ya xl(strlit "nodes")ns)by(unfold Ya,xl;lk;reflexivity).
assert(Ldl:Ya xl(strlit "d")dw)by(unfold Ya,xl,x6;lk;reflexivity).
assert(W0:YbYK xl live).
{ exists root,(n2w 0);unfold Ya,xl;lk;split;[reflexivity|split;[exact Vr|split;[reflexivity|left;reflexivity]]]. }
destruct(YbYL xl xw ns _ live tag dw Oxl Lnl Ldl Bits W0 Ew')as(nw&pw&Lnw&Lvn&Lpw&Lvp).
destruct(Yfj4 xl xw(strlit "t")Ew' ltac:(vm_compute;reflexivity))as(Ktw&Fr).
assert(Mw:memory xw=memory e)by(rewrite<-Mxl;exact(f_equal(@memory 64 F)Fr)).
assert(Dw':memaddrs xw=memaddrs e)by(rewrite<-Dxl;exact(f_equal(@memaddrs 64 F)Fr)).
assert(Cxw:code xw=Yi)by exact(eq_trans(f_equal(@code 64 F)Fr)(eq_trans C6 C4x)).
assert(Gw:FLOOKUP(globals xw)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr")).
{ assert(Gq:globals xw=globals xl)by exact(f_equal(@globals 64 F)Fr);rewrite Gq;change(FLOOKUP(globals z6)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G6.
change(FLOOKUP(globals z4)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G4;exact G1. }
assert(Ttw:FLOOKUP(locals xw)(strlit "t")=Some(ValWord tab))by(rewrite Ktw;unfold xl,x6;lk;exact Lt4).
assert(Vxw:FLOOKUP(locals xw)(strlit "value")=Some(Val value)).
{ rewrite(proj1(Yfj4 xl xw(strlit "value")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6,x4,x2,x1,e2;lk;exact Lv. }
assert(Dxw:FLOOKUP(locals xw)(strlit "d")=Some(ValWord dw)).
{ rewrite(proj1(Yfj4 xl xw(strlit "d")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6;lk;reflexivity. }
apply YgU in L;destruct L as[[E0 _]|(bdl&lsl&rtl&vall&zl&Enl&Runl&_&_&L)];[discriminate E0|].
destruct(YeWj xw bdl lsl rtl Cxw Enl)as(-> &Vl&Tlx).
set(cl:=set_locals lsl(dec_clock xw))in*.
assert(Tcl:Ya cl(strlit "t")tab)by(unfold Ya;rewrite Tlx;exact Ttw).
pose proof(YeWX e cl _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cxw(eq_sym Ce))Mw Dw' Gw Tcl)as Rdcl.
assert(Mcl:mapped cl)by(split;[exact Cxw|change(memaddrs xw=ordinaryDomain);rewrite Dw';exact(proj2 M)]).
assert(Vcl:FLOOKUP(locals cl)(strlit "value")=Some(Val value))by(rewrite Vl;exact Vxw).
pose proof(YeWc e cl _ _ _ _ _ Pool Mw Dw')as Poolcl.
set(xnl:=set_var(strlit "nl")vall(set_locals(locals xw)zl))in L.
apply YgU in L;destruct L as[[E0 _]|(bdn&lsn&rtn&valn&zn&Enn&Runn&_&_&L)];[discriminate E0|].
assert(Cz:code zl=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Runl);exact Cxw).
destruct(Yfiz xnl bdn lsn rtn Cz Enn)as(-> &Bit&Tn).
set(c3:=set_locals lsn(dec_clock xnl))in*.
assert(Tc3:Ya c3(strlit "t")tab)by(unfold Ya;rewrite Tn;unfold xnl;lk;exact Ttw).
destruct(YeWd cl zl r hp pos next live0 slots value vall Rdcl Mcl Vcl Poolcl Bal Nx C2 Sbb Al S8 Runl c3 Cz eq_refl eq_refl eq_refl Tc3)
as((nlw& -> &Nlb) &pos' &free' &next' &Rd3).
assert(Bit':FLOOKUP(locals c3)(strlit "bit")=Some(ValWord dw))by(rewrite Bit;unfold xnl;lk;exact Dxw).
destruct(Yfiv c3 zn tab _ _ _ _ _ _ _ _ _ hp dw valn Rd3 Bit' Runn)as(idx&nodes' &cap' & -> &Ixb&Le&M40&Fit' &Cs0).
change(YcZ(table_arrays_at r))with cap in Le,Nlb,Cs0.
set(xni:=set_var(strlit "ni")(ValWord idx)(set_locals(locals xnl)zn))in L.
apply YeD in L;destruct L as[[E0 _]|[L|(xa&Ea&L)]];[discriminate E0|nostore L|].
destruct(assign_eval _ _ _ _ Ea)as(va&Eva& ->).
assert(Ltni:FLOOKUP(locals xni)(strlit "t")=Some(ValWord tab))by(unfold xni,xnl;lk;exact Ttw).
pose proof(tab_ld xni tab _ va Ltni Eva)as Va;change(memory xni)with(memory zn)in Va;rewrite M40 in Va;subst va.
set(xa:=set_var(strlit "nodes")(Val(Word nodes'))xni)in L.
assert(Ln:FLOOKUP(locals xa)(strlit "nodes")=Some(ValWord nodes'))by(unfold xa;lk;reflexivity).
assert(Lni:FLOOKUP(locals xa)(strlit "ni")=Some(ValWord idx))by(unfold xa,xni;lk;reflexivity).
assert(Lnlf:FLOOKUP(locals xa)(strlit "nl")=Some(ValWord nlw))by(unfold xa,xni,xnl;lk;reflexivity).
assert(Lnn:FLOOKUP(locals xa)(strlit "n")=Some(ValWord nw))by(unfold xa,xni,xnl;lk;exact Lnw).
assert(Lpp:FLOOKUP(locals xa)(strlit "p")=Some(ValWord pw))by(unfold xa,xni,xnl;lk;exact Lpw).
assert(Jn:w2n nw<=cap')by(pose proof(B nw Lvn);lia).
assert(Jp:w2n pw<=cap')by(destruct Lvp as[->|Lv'];[rewrite w2n_n2w;cbn;lia|pose proof(B pw Lv');lia]).
assert(Jl:w2n nlw<=cap')by lia.
assert(Cs:(nodes',cap')=(ns,cap) /\(w2n a+8<=w2n ns \/w2n ns+(cap+1)*32<=w2n a) \/w2n hp<=w2n nodes').
{ destruct Cs0 as[Eq|H];[left;split;[exact Eq|exact(proj1 Ap)]|right;exact H]. }
clear -L Hd D Ln Lni Lnlf Lnn Lpp Ixb Jn Jp Jl Fit' Ah Cs.
apply YeD in L;destruct L as[[E0 _]|[L|(y1&E1&L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|].
destruct(YeWu _ _ _ _ E1)as(Q&_&_);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply YeD in L;destruct L as[[E0 _]|[L|(y2&E2&L)]];[discriminate E0|nfin L Ln Lnlf Jl D Fit' Ah Cs|].
destruct(YeWu _ _ _ _ E2)as(Q&_&_);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply YeD in L;destruct L as[[E0 _]|[L|(y3&E3&L)]];[discriminate E0|nfin L Ln Lnn Jn D Fit' Ah Cs|].
destruct(YeWu _ _ _ _ E3)as(Q&_&_);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply YeD in L;destruct L as[[E0 _]|[L|(y4&E4&L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));
(apply YeD in L;destruct L as[[E0 _]|[L|(y5&E5&L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|];
destruct(YeWu _ _ _ _ E5)as(Q&_&_);rewrite<-Q in Ln,Lni;nfin L Ln Lni Ixb D Fit' Ah Cs). }
rewrite<-(kl _ _(strlit "nodes")_ E4 ltac:(vm_compute;reflexivity))in Ln.
rewrite<-(kl _ _(strlit "ni")_ E4 ltac:(vm_compute;reflexivity))in Lni.
rewrite<-(kl _ _(strlit "p")_ E4 ltac:(vm_compute;reflexivity))in Lpp.
apply YeD in L;destruct L as[[E0 _]|[L|(y6&E6&L)]];[discriminate E0| |nostore L].
apply YFo in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[hdr_bad L Hd|].
apply YFo in L;destruct L as[[E0 _]|(w' &_&L)];[discriminate E0|];destruct(negb(bool_decide(w'=n2w 0)));
nfin L Ln Lpp Jp D Fit' Ah Cs.
Qed.

 
Example Yfj6:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_set"))(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfj7:FLOOKUP Yi(strlit "htab_set")=Some(params(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End QbHz.

Module QbI0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNf Qcv Qdy QiY QjX QfM QcT Qbl Qau Qaj Qax QG QQ QN QT QJ Qaf Qao QbHg QbQ Qa5 Qfi Qas QaI Qjd Qmy QbHz Qm6 QU QdZ Qab Qci Qdz.
Open Scope N_scope.
Local Opaque evaluate.

Definition Yfj8(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_new")|_=>false end.
Example constructor_heap_checks:
forallb(YaG Yfj8 QiY.writer_family)(functions guestAst)=true/\
forallb(YaG Yfj8 Yje)(functions guestAst)=true/\
excludes_site Yfj8 Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yfj9 input ctxt s0 k name q s body ls rt rv fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(DecCall name One(strlit "htab_new")Yfi9 q)s ->
QJ.entry_call s(strlit "htab_new")Yfi9 body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->
exists tab stop,rv=ValWord tab/\sourceBase<=w2n tab/\YxE fin tab stop 20 24.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W&I&B).
destruct(Ydcn start s Yfj8(DecCall name One(strlit "htab_new")Yfi9 q)M(Yae _ _ _ D)W I eq_refl eq_refl B eq_refl At)
as(tab&Ptr&Base&High&Align).
destruct(YfiA _ _ _ _(proj1 Ms)Enter)as(-> &K&Cap).
destruct(Y1S(set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(Id&stop&New).
exists tab,stop;auto.
Qed.

Lemma YfjA {F}(s:state 64 F)name key value tab lo b ls rt:
mapped s ->sourceBase<=w2n tab ->Ya s name tab ->YNX s lo tab 20 24 ->
QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,YK7(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
destruct(Ydh s _ _ b ls rt _ _ _ 0%nat(strlit "t")(Var Local name)
(proj1 M)Enter Yfj7 eq_refl eq_refl)as(t&_&Arg&T).
change(FLOOKUP(locals s)name=Some(ValWord t))in Arg;rewrite Tab in Arg;injection Arg as<-.
destruct New
as(hp&a&Ptr&_&Lim&Contents&_).
exists hp,({|Yx:=tab;Yau:=20;table_lanes:=3;table_arrays_at:=a|}).
split;[exact M|split;[exact T|split;[exact Ptr|split;[exact Lim|]]]].
split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|]]].
apply(YJg(set_locals ls(dec_clock s))hp tab 20 24 a).
exact(YfF s _ hp hp tab 20 24 3 a Contents(N.le_refl _) (YbbF _(or_introl eq_refl))eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma YfjB {F}(s:state 64 F)name key value tab stop b ls rt:
mapped s ->sourceBase<=w2n tab ->Ya s name tab ->YxE s tab stop 20 24 ->
QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,YK7(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
apply(YfjA s name key value tab(n2w 0)b ls rt M Base Tab);[|exact Enter].
apply(created_state s(n2w 0)tab stop 20 24 New).
change(24<=w2n tab);change(2701131776<=w2n tab)in Base;lia.
Qed.
End QbI0.

Module QUE.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Import QbHg Qwe Qkw Qjs Qbi Qbh Qao Q6y Qtm QbD Qky.
Import asm.
Import panLang.
Local Opaque evaluate Yi.
Definition YfjC:prog 64:=match Ycs with Dec _ _ _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition Y6C:exp 64:=panLang.Load One(Op Add[Var Global(strlit "ev");Const(n2w 112)]).
Definition YfjD off:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w off)]).
Example written_prefix_shape:Ycs=
Dec(strlit "msg")One Y6C(Dec(strlit "te")One(YfjD 8)
(Dec(strlit "benv")One(YfjD 0)(DecCall(strlit "written")One(strlit "htab_new")Yfi9 YfjC))).
Proof. reflexivity. Qed.
Local Opaque YfjC.

Lemma YfjE {F} root(start s t:state 64 F)key e q raised ret:
reached root start(Dec key One e q)s ->evaluate(Dec key One e q,s)=(Ydt raised ret,t) ->
exists w u,eval s e=Some(ValWord w) /\reached root start q(set_var key(ValWord w)s) /\
evaluate(q,set_var key(ValWord w)s)=(Ydt raised ret,u) /\Yl t=Yl u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[x|]eqn:X in E;[|destruct raised;discriminate].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|destruct raised;discriminate].
destruct(Ye9 x(eq_sym Sh))as(w& ->).
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists w,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.

Theorem YfjF {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y6C=Some(ValWord msg) ->
reached root start Ycs s ->evaluate(Ycs,s)=(Ydt raised ret,t) ->
exists hp stop next last te ben,Yo s hp/\Ya next(strlit "written")hp/\
YxE next hp stop 20 24/\scan next/\reached root start YfjC next/\
evaluate(YfjC,next)=(Ydt raised ret,last) /\Yl t=Yl last/\
YfiC s next/\memaddrs next=memaddrs s/\be next=be s/\Yj s msg 8=Word te/\Yj s msg 0=Word ben/\
Ya next(strlit "msg")msg/\Ya next(strlit "te")te/\Ya next(strlit "benv")ben/\
forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Msg At Run;rewrite written_prefix_shape in At,Run.
destruct(YfjE _ _ _ _ _ _ _ _ _ At Run)as(m&u&V&At1&R1&F1).
rewrite Msg in V;injection V as<-.
destruct(YfjE _ _ _ _ _ _ _ _ _ At1 R1)as(te&v&ReadTe&At2&R2&F2).
destruct(YfjE _ _ _ _ _ _ _ _ _ At2 R2)as(ben&w&ReadBen&At3&R3&F3).
destruct(YIq _ _ _ _ ReadTe)as(m&Local&Te).
unfold Ya in Local;cbn[set_var set_locals locals]in Local;rewrite FLOOKUP_UPDATE in Local;injection Local as<-.
destruct(YIq _ _ _ _ ReadBen)as(m&Local&Ben).
unfold Ya in Local;cbn[set_var set_locals locals]in Local;rewrite !FLOOKUP_UPDATE in Local;injection Local as<-.
match type of R3 with evaluate(_,?x)=_=>set(caller:=x)in*end.
assert(Gc:scan caller)by(exact(Yx6 s caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M eq_refl eq_refl eq_refl eq_refl Own Gr)).
destruct(YfiD root start caller w _ YfjC raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
M Gc Own At3 R3)as(hp&stop&next&last&Ptr&Written&New&G&Vis&End&F4&Names&Loc&Keep).
exists hp,stop,next,last,te,ben;split;[exact Ptr|split;[exact Written|split;[exact New|split;[exact G|split;[exact Vis|split;[exact End|]]]]]].
split;[now rewrite F1,F2,F3,F4|split;[exact Names|]].
pose proof(YbD _ _ _ _ Vis)as Dom;pose proof(YbD _ _ _ _ At)as D0.
pose proof(reached_byte_order _ _ _ _ Vis)as Byte;pose proof(reached_byte_order _ _ _ _ At)as B0.
split;[congruence|split;[congruence|split;[exact Te|split;[exact Ben|]]]].
repeat split;try exact Keep;unfold Ya;rewrite Loc by discriminate;unfold caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QUE.

Module QbI1.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Import QbHg Qwe Qkw Qjs Qao Q6y Qtm QbD Qky.
Import asm.
Import panLang.
Import Qa7 QUE QbHf QqE Qap Qgb Qfj QaB.
Local Opaque evaluate Yi.
Definition sender_read:exp 64:=panLang.Load One(Op Add[Var Local(strlit "te");Const(n2w 0)]).
Definition YfjG:prog 64:=match YfjC with Seq _ q=>q|_=>Skip end.
Example written_first_site:YfjC=Seq(Yfi6 sender_read)YfjG.
Proof. reflexivity. Qed.
Local Opaque YfjG.
Local Example setter_safe:evm_safe_callee 12(strlit "htab_set")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfjH {F}(s t:state 64 F)e q raised ret:
code s=Yi ->evaluate(Seq(Yfi6 e)q,s)=(Ydt raised ret,t) ->
exists u,evaluate(Yfi6 e,s)=(None,u) /\evaluate(q,u)=(Ydt raised ret,t).
Proof.
intros C E;destruct raised;[|exact(YaD(Yfi6 e)q s t ret eq_refl E)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yfi6 e,s))as[[r|]u]eqn:B;[|exists u;auto].
injection E as ->_;exfalso;exact(YbNh _ _ _(Ym7 12 _ setter_safe)s u ret C B).
Qed.

Theorem YfjI {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y6C=Some(ValWord msg) ->
reached root start Ycs s ->evaluate(Ycs,s)=(Ydt raised ret,t) ->
exists tab stop next last te ben,Yo s tab/\Yo next stop/\aligned 3 stop/\w2n tab+88<=w2n stop<=w2n Yz/\
Ya next(strlit "written")tab/\YGN next stop tab 20 24(YvH YzV tab 24) /\scan next/\
reached root start YfjG next/\evaluate(YfjG,next)=(Ydt raised ret,last) /\Yl t=Yl last/\
YfiC s next/\Yj s msg 8=Word te/\Yj s msg 0=Word ben/\
Ya next(strlit "msg")msg/\Ya next(strlit "te")te/\Ya next(strlit "benv")ben/\
forall a,w2n a+8<=w2n tab \/w2n stop<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Rd Root Run.
destruct(YfjF root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab&stop&gate&last&te&ben&H&Written&New&G&Vis&Tail&Frame&Names&D&B&Tv&Bv&Lm&Lt&Lb&Keep).
assert(Mg:mapped gate).
{ split;[|rewrite D;exact(proj2 M)].
pose proof(Yll _ _ _ _ Vis)as V;pose proof(Yll _ _ _ _ Root)as R;pose proof(proj1 M);congruence. }
rewrite written_first_site in Vis,Tail.
destruct(YfjH _ _ _ _ _ _(proj1 Mg)Tail)as(next&Insert&End).
destruct(Yfi7 _ _ _ _ _ Mg Written New Insert)as(Gl&Loc&Ptr&Ready&Kept).
pose proof New as(Hp&Al&Size&_).
destruct(evaluate_invariants _ _ _ _ Insert)as(D1&_&B1&_).
assert(Old:forall a,w2n a+8<=w2n tab \/w2n stop<=w2n a ->memory next a=memory s a).
{ intros a Out;rewrite Kept by exact Out;apply Keep;lia. }
assert(Scan:scan next).
{ refine(Yeoy s next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab stop 48
ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H Ptr Al ltac:(lia)_(eq_trans D1 D) (eq_trans B1 B)_).
- intros k InK;rewrite Gl;exact(Names k InK).
- intros;apply Old;tauto. }
exists tab,stop,next,last,te,ben;split;[exact H|split;[exact Ptr|split;[exact Al|split;[exact Size|]]]].
assert(Vn:reached root start YfjG next)by(eapply reached_child;[exact Vis|apply seq_right_run;exact Insert]).
assert(NamesEnd:YfiC s next)by(intros key I;rewrite Gl;exact(Names key I)).
unfold Ya in*;rewrite Loc;exact(conj Written(conj Ready(conj Scan(conj Vn(conj End(conj Frame(conj NamesEnd(conj Tv(conj Bv(conj Lm(conj Lt(conj Lb Old)))))))))))).
Qed.
End QbI1.

Module QbI2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Definition YfjJ(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "te") &&
(w2n off=?0) &&(w2n v=?1)
|_=>false end.
Definition YON:=Eval vm_compute in fwd_iter 30(callees Ycs).
Definition YfjK f:=existsb(fun g=>bool_decide(f=g))YON.
Example sender_scope:
forallb(YaG YfjJ YfjK)(functions guestAst)=true/\
forallb YfjK(callees Ycs)=true/\
excludes_site YfjJ YfjK YfjG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YfjL {F} mark(en s:state 64 F)site:
forallb(YaG mark YfjK)(functions guestAst)=true ->
code en=Yi ->reached Ycs en site s ->mark site=true ->lreach Ycs en site s.
Proof.
intros Closed C Visit Mark;destruct(YfWv _ _ _ _ Visit)as[R|(p&u&f&args&bd&ls&sh&L&Call&E&Path)];[exact R|].
pose proof((proj1(forallb_forall _ _))(proj1(proj2 sender_scope))_(YJU _ _ _ _(lreach_sub _ _ _ _ L)Call))as Member.
pose proof(Yc2 _ _ _ _ C L)as Cu.
pose proof(YaT mark YfjK Closed bd(set_locals ls(dec_clock u))_ _ Cu
(Yeq mark YfjK Closed _ _ _ _ _ _ Cu E Member)Path)as Off;congruence.
Qed.

Lemma YfjM input ctxt s0 k en site s xs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->lreach Ycs en site s ->YN site(strlit "htab_set")xs ->
exists gate tab stop,sourceBase<=w2n tab/\Ya gate(strlit "written")tab/\YxE gate tab stop 20 24/\
lreach Ycs en YfjC gate/\lreach YfjC gate site s.
Proof.
intros D start Root R Here.
pose proof(lr0 Ycs en)as P.
rewrite written_prefix_shape in R.
change(lreach Ycs en(Dec(strlit "msg")One Y6C
(Dec(strlit "te")One(YfjD 8)(Dec(strlit "benv")One(YfjD 0)
(DecCall(strlit "written")One(strlit "htab_new")Yfi9 YfjC))))en)in P.
do 3(adv P R Here).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(cb&cl&cr&created_value&fin&NewEntry&Run&_&P1&R1)];[notsite Here|].
destruct(Yfj9 input ctxt s0 k _ _ _ _ _ _ _ _ D
(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ P))NewEntry Run)as(tab&stop& -> &Base&New).
lazymatch type of R1 with lreach _ ?gate _ _=>exists gate,tab,stop end;split;[exact Base|split;[apply YsI|split;[exact New|exact(conj P1 R1)]]].
Qed.

Theorem YfjN input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->reached Ycs en site s ->YfjJ site=true ->
YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,YK7(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct sender_scope as(Closed&Children&Tail).
destruct(YfjM input ctxt s0 k en site s xs D Root
(YfjL YfjJ en s site Closed(proj1 Me)Visit Mark)Here)
as(gate&tab&stop&Base&Written&New&P1&R1).
rewrite written_first_site in P1,R1.
destruct(tseq _ _ _ _ _ _ _ P1 R1)as[(-> &_)|[At|(z&Run1&P2&R2)]];[discriminate Mark| |].
2:{ pose proof(YaT YfjJ YfjK Closed _ _ _ _(Yc2 _ _ _ _(proj1 Me)P2)Tail(Yac _ _ _ _ R2));congruence. }
destruct(lreach_first _ _ _ _ At)as[(-> & ->)|(p&u&L&_)];[|inversion L].
destruct Here as[_<-].
eapply YfjB;[exact Ms|exact Base|exact Written|exact New|exact Enter].
Qed.
End QbI2.

Module Q6c.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Import QbHg Qwe Qkw Qjs Qao Q6y Qtm QbD Qky.
Import asm.
Import panLang.
Import Qa7 QUE QbHf QqE Qap Qgb Qfj QaB.
Import extra.
Import QF1 QbI1 Qjd Qdz.
Local Opaque evaluate Yi.
Definition YfjO:=YfjD 32.
Definition recipient_guard:exp 64:=Cmp asm.Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Definition YfjP:=If recipient_guard(Yfi6 YfjO)Skip.
Definition YfjQ:=match YfjG with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Definition value_args:=match YfjG with DecCall _ _ _ args _=>args|_=>[]end.
Example recipient_prefix_shape:YfjG=
DecCall(strlit "vz")One(strlit "u256_is_zero")value_args(Seq YfjP YfjQ).
Proof. reflexivity. Qed.
Local Opaque YfjQ value_args.
Definition YRe {F}(s t:state 64 F) (tab:word 64):=
YfiC s t/\memaddrs t=memaddrs s/\be t=be s/\
(exists hp top,Yo s hp/\Yo t top/\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/w2n Yz<=w2n a ->memory t a=memory s a.
Lemma YfjR {F}(s t:state 64 F)tab:
YfiE s tab ->sourceBase<=w2n tab ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->exists top,Yo t top/\aligned 3 top/\w2n h<=w2n top<=w2n Yz/\
forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->YfiE t tab.
Proof.
intros(h&ar&H&A&Max&Ct&Sep)Base D B Move;destruct(Move h H)as(top&Ptr&Al&Size&Keep).
exists top,ar;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|split;[|exact Sep]]]].
refine(YfF s t h top tab 20 24 3 ar Ct(proj1 Size) (YbbF _(or_introl eq_refl))eq_refl D B _).
intros b n a Seg In;apply Keep;pose proof(Yha s h tab 20 24 ar Ct Base ltac:(lia)b n Seg)as(_&_&Bound).
unfold YB in In;lia.
Qed.
Lemma YfjS {F} root(start s t:state 64 F)raised ret tab ptr:
mapped s ->YfiE s tab ->Ya s(strlit "written")tab ->(forall v,eval s YfjO=Some v ->v=ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
reached root start(Seq YfjP YfjQ)s ->
evaluate(Seq YfjP YfjQ,s)=(Ydt raised ret,t) ->
exists v,reached root start YfjQ v/\evaluate(YfjQ,v)=(Ydt raised ret,t) /\
locals v=locals s/\YfiE v tab/\YRe s v tab.
Proof.
intros M State W Read Base Fit At E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YfjP,s))as[[r|]v]eqn:Opt.
{ injection E as ->_;destruct raised.
- exfalso;unfold YfjP in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate Opt;destruct(negb _);[|rewrite evaluate_eqn in Opt;discriminate Opt].
exact(YbNh(strlit "htab_set") [Var Local(strlit "written");YfjO;Const(n2w 1)]None
(Ym7 12(strlit "htab_set")ltac:(vm_compute;reflexivity))s v ret(proj1 M)Opt).
- exfalso;unfold YfjP in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _);[exact(Ymh(Yfi6 YfjO)eq_refl s v ret Opt)|rewrite evaluate_eqn in Opt;discriminate]. }
exists v;split;[eapply reached_child;[exact At|apply seq_right_run;exact Opt]|split;[exact E|]].
unfold YfjP in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt;destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- assert(Key:eval s YfjO=Some(ValWord ptr)).
{ destruct(Qay.YbC _ _ _ _ _ Opt Logic.I)as(vs&p&ls&rt&rv&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YfjO;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YfjO)as[a|]eqn:R in Args;[rewrite(Read a R)in R;exact R|discriminate Args]. }
destruct(YfiG s v tab ptr _ M W Key Base Fit State Opt)as(Sv&G&L&Grow&Keep).
destruct(evaluate_invariants _ _ _ _ Opt)as(D&_&B&_);exact(conj L(conj Sv(conj G(conj D(conj B(conj Grow Keep)))))).
- rewrite evaluate_eqn in Opt;injection Opt as<-;split;[reflexivity|split;[exact State|]].
destruct State as(h&ar&H&_);split;[intros k In;reflexivity|split;[reflexivity|split;[reflexivity|split;[exists h,h;auto using N.le_refl|intros;reflexivity]]]].
Qed.
End Q6c.

Module QbI3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ QbI2 Q6c QF1 Qbg Qad Qae Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Definition YfjT(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "msg") &&
(w2n off=?32) &&(w2n v=?1)
|_=>false end.
Example recipient_scope:
forallb(YaG YfjT YfjK)(functions guestAst)=true/\
excludes_site YfjT YfjK YfjQ=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YfjU input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->reached Ycs en site s ->YfjT site=true ->
YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,YK7(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct recipient_scope as(Closed&Tail).
destruct(YfjM input ctxt s0 k en site s xs D Root
(YfjL YfjT en s site Closed(proj1 Me)Visit Mark)Here)
as(gate&tab&stop&Base&Written&New&P&R).
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[At|(z&Run1&P2&R2)]];[discriminate Mark| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> &_)|(? & ? &L&_)];[discriminate Mark|inversion L]. }
destruct(Yfi7 _ _ _ _ _ Mg Written New Run1)as(_&Loc&Ptr&Owned&_).
pose proof New as(_&Al&Size&_).
pose proof(YfiF z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YQ _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> &_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[discriminate Mark|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(YbQ 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look
(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yo cond stop)by(unfold Yo;rewrite Gl;exact Ptr).
assert(Sc:YfiE cond tab).
{ apply(YfjR z cond tab State Base Dom Byte).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> &_)|[At|(u&_&P4&R4)]];[discriminate Mark| |].
2:{ pose proof(YaT YfjT YfjK Closed _ _ _ _(Yc2 _ _ _ _(proj1 Me)P4)Tail(Yac _ _ _ _ R4));congruence. }
unfold YfjP in At.
destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(-> &_)|(w&_&_&In)];[discriminate Mark|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? &L&_)];try solve[inversion L|discriminate Mark].
destruct Here as[_<-];eapply YfjA;[exact Ms|exact Base|exact Wc|exact Sc|exact Enter].
Qed.
End QbI3.

Module QbI4.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Import QbHg Qwe Qkw Qjs Qao Q6y Qtm QbD Qky.
Import asm.
Import panLang.
Import Qa7 QUE QbHf QqE Qap Qgb Qfj QaB.
Import extra.
Import QF1 QbI1 Qjd Qdz Qbi Qbh Q6c QzG Qbg.
Local Opaque evaluate Yi.
Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example zero_safe:evm_safe_callee 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfjV {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y6C=Some(ValWord msg) ->
YrF s msg bs ->reached root start Ycs s ->evaluate(Ycs,s)=(Ydt raised ret,t) ->
exists tab gate last te ben,Yo s tab/\YfiE gate tab/\scan gate/\YRe s gate tab/\
reached root start YfjQ gate/\evaluate(YfjQ,gate)=(Ydt raised ret,last) /\Yl t=Yl last/\
Yj s msg 8=Word te/\Yj s msg 0=Word ben/\
Ya gate(strlit "written")tab/\Ya gate(strlit "msg")msg/\Ya gate(strlit "te")te/\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd(ptr&Lower&Upper&_&Recipient)Root Run.
destruct(YfjI root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab&stop&gate&outer&te&ben&H&Hp&Al&Size&W&Ready&Sg&Visit&Tail&Frame&Names&Tv&Bv&Lm&Lt&Lb&Keep).
pose proof(proj1(proj1 Gr))as(base&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(C:code gate=Yi)by(rewrite(Yll _ _ _ _ Visit),<-(Yll _ _ _ _ Root);exact(proj1 M)).
assert(D:memaddrs gate=memaddrs s)by(rewrite(YbD _ _ _ _ Visit),(YbD _ _ _ _ Root);reflexivity).
assert(B:be gate=be s)by(rewrite(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(YfiF gate tab stop Hp Al(proj2 Size)ltac:(lia)Ready)as State.
rewrite recipient_prefix_shape in Visit,Tail.
destruct(Yd7w raised root start gate outer(strlit "vz")One _ _ _ ret C
(Ym7 2 _ zero_safe)Visit Tail)as(vs&p&ls&rt&val&mid&last&Args&Look&Call&E&Next&RunIf&Finish).
set(v:=set_var(strlit "vz")val(set_locals(locals gate)mid))in*.
rewrite C in Look.
pose proof(YbQ 2 _ zero_reader vs p ls rt Look(set_locals ls(dec_clock gate))mid _ C E)as Data.
assert(Mem:memory v=memory gate)by(exact(f_equal fst Data)).
assert(Gl:globals v=globals gate)by(exact(f_equal snd Data)).
destruct(evaluate_invariants _ _ _ _ E)as(Dv&_&Bv' &_).
assert(Mv:mapped v)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|change(memaddrs mid=ordinaryDomain);rewrite Dv;change(memaddrs gate=ordinaryDomain);rewrite D;exact(proj2 M)]).
assert(Hv:Yo v stop)by(unfold Yo;rewrite Gl;exact Hp).
assert(Sv:YfiE v tab).
{ apply(YfjR gate v tab State ltac:(lia)Dv Bv').
intros h Hh;unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
exists stop;split;[exact Hv|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Loc:forall k,k<>strlit "vz" ->FLOOKUP(locals v)k=FLOOKUP(locals gate)k).
{ intros k Ne;unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Msg:Ya v(strlit "msg")msg)by(unfold Ya;rewrite Loc by discriminate;exact Lm).
assert(Wv:Ya v(strlit "written")tab)by(unfold Ya;rewrite Loc by discriminate;exact W).
assert(Rv:forall z,eval v YfjO=Some z ->z=ValWord ptr).
{ change(forall z,eval v(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some z ->z=ValWord ptr).
intros z E0;change(match eval v(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs v)(memory v)(structs v)|_=>None end=Some z)in E0.
rewrite(Ybd _ _ _ _ Msg)in E0;cbn[mem_load mem_load_f]in E0.
cbn[ValWord]in E0;destruct(classical_dec _)in E0;try discriminate E0.
unfold Yj in Recipient;rewrite Mem,Keep in E0 by(left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia).
rewrite Recipient in E0;injection E0 as<-;reflexivity. }
destruct(YfjS root start v last raised ret tab ptr Mv Sv Wv Rv Lower ltac:(lia)Next RunIf)
as(z&At&End&Lz&Sz&Gz&Dz&Bz& (hv&hz&Pv&Pz&Growth) &Kept).
unfold Yo in Hv,Pv;rewrite Hv in Pv;injection Pv as<-.
pose proof Sz as(h&ar&Ph&Az&Hz&_);unfold Yo in Ph,Pz;rewrite Pz in Ph;injection Ph as<-.
assert(Old:forall a,w2n a+8<=w2n tab \/w2n Yz<=w2n a ->memory z a=memory s a).
{ intros a Out;rewrite Kept by exact Out;rewrite Mem;apply Keep;lia. }
assert(G:YfiC s z)by(intros k I;rewrite(Gz k I),Gl;exact(Names k I)).
assert(Dend:memaddrs z=memaddrs s)by(exact(eq_trans Dz(eq_trans Dv D))).
assert(Bend:be z=be s)by(exact(eq_trans Bz(eq_trans Bv' B))).
assert(Scan:scan z).
{ refine(Yeoy s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab hz 48 ltac:(lia)ltac:(lia)ltac:(lia)
M(proj1 Gr)(proj2 Gr)Own H Pz Az ltac:(lia)G Dend Bend _);intros;apply Old;tauto. }
exists tab,z,last,te,ben;split;[exact H|split;[exact Sz|split;[exact Scan|split]]].
- split;[exact G|split;[exact Dend|split;[exact Bend|split;[exists tab,hz;split;[exact H|split;[exact Pz|lia]]|exact Old]]]].
- split;[exact At|split;[exact End|split;[exact(eq_trans Frame Finish)|split;[exact Tv|split;[exact Bv|]]]]].
unfold Ya in*;rewrite Lz;repeat split;rewrite Loc by discriminate;assumption.
Qed.
End QbI4.

Module Q9x.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Import QbHg Qwe Qkw Qjs Qao Q6y Qtm QbD Qky.
Import asm.
Import panLang.
Import Qa7 QUE QbHf QqE Qap Qgb Qfj QaB.
Import extra.
Import QF1 QbI1 Qjd Qdz Qbi Qbh Q6c QzG Qbg QbI4.
Local Opaque evaluate Yi.
Definition Yjq:=match YfjQ with DecCall _ _ _ _ q=>q|_=>Skip end.
Example second_binding_shape:YfjQ=DecCall(strlit "set_for")One(strlit "htab_new")Yfi9 Yjq.
Proof. reflexivity. Qed.
Local Opaque Yjq.

Theorem YfjW {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y6C=Some(ValWord msg) ->
YrF s msg bs ->reached root start Ycs s ->evaluate(Ycs,s)=(Ydt raised ret,t) ->
exists written second stop gate last te ben,Yo s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\
YAr gate Ymd written 20 24 second/\YxE gate second stop 20 24/\scan gate/\YRe s gate written/\
reached root start Yjq gate/\evaluate(Yjq,gate)=(Ydt raised ret,last) /\Yl t=Yl last/\
Yj s msg 8=Word te/\Yj s msg 0=Word ben/\
Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\
Ya gate(strlit "msg")msg/\Ya gate(strlit "te")te/\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd Rec Root Run.
destruct(YfjV root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec Root Run)
as(tab&gate&outer&te&ben&H&State&Sg& (Names&D&B&Grow&Keep) &At&Tail&Frame&Tv&Bv&W&Lm&Lt&Lb).
assert(Mg:mapped gate).
{ split;[rewrite(Yll _ _ _ _ At),<-(Yll _ _ _ _ Root);exact(proj1 M)|rewrite D;exact(proj2 M)]. }
pose proof(proj1(proj1 Gr))as(base&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Rec as(ptr&Lower&Upper&_).
assert(Base:sourceBase<=w2n tab)by lia.
rewrite second_binding_shape in At,Tail.
destruct(YfiD root start gate outer(strlit "set_for")Yjq raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
Mg Sg Own At Tail)as(second&stop&z&last&Hp&Sf&New&Sz&Atz&End&Fz&Nz&Loc&Kept).
pose proof New as(Pz&Az&Size&_).
pose proof(Yekr gate Ymd tab 20 24 second State Base ltac:(lia)Hp)as Within.
assert(Dz:memaddrs z=memaddrs gate)by(rewrite(YbD _ _ _ _ Atz),(YbD _ _ _ _ At);reflexivity).
assert(Bz:be z=be gate)by(rewrite(reached_byte_order _ _ _ _ Atz),(reached_byte_order _ _ _ _ At);reflexivity).
assert(Ret:YAr z Ymd tab 20 24 second).
{ refine(Yeks gate z _ _ _ _ 3 second Within Base ltac:(lia) (YbbF _(or_introl eq_refl))eq_refl Dz Bz _ _).
- intros h Hh;unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as<-;exists stop;split;[exact Pz|split;[exact Az|lia]].
- intros c _ Fit;apply Kept;now left. }
assert(Order:w2n tab+88<=w2n second).
{ destruct Within as(h&ar&_&_&_&Ct&_&Bound).
exact(Bound tab 88(or_introl(conj eq_refl eq_refl))). }
exists tab,second,stop,z,last,te,ben;split;[exact H|split;[exact Base|split;[exact Order|split;[exact Ret|split;[exact New|split;[exact Sz|split]]]]]].
- split;[intros k I;rewrite(Nz k I);exact(Names k I)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|split]]].
+exists tab,stop;split;[exact H|split;[exact Pz|lia]].
+intros a Out;rewrite Kept;[now apply Keep|destruct Out;[left|right];lia].
- split;[exact Atz|split;[exact End|split;[exact(eq_trans Frame Fz)|split;[exact Tv|split;[exact Bv|]]]]].
unfold Ya in*;repeat split;try exact Sf;rewrite Loc by discriminate;assumption.
Qed.
End Q9x.
