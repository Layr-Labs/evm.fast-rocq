From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0004 ProofBatch0013 ProofBatch0012 ProofBatch0039 ProofBatch0038 ProofBatch0030 ProofBatch0015 ProofBatch0045 ProofBatch0037 ProofBatch0014 ProofBatch0022 ProofBatch0028 ProofBatch0034 ProofBatch0018 ProofBatch0049 ProofBatch0047 ProofBatch0052 ProofBatch0046 ProofBatch0024 ProofBatch0026 ProofBatch0036 ProofBatch0043 ProofBatch0042 ProofBatch0006 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0016 ProofBatch0007 ProofBatch0033 ProofBatch0051 ProofBatch0044 ProofBatch0027 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0003 ProofBatch0031 ProofBatch0011 ProofBatch0025 ProofBatch0032 ProofBatch0019 ProofBatch0041 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src Require option.

Module Qakb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qba Quy Qpi Qes Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qq5 Qw0 Qcy QbQ QaA QaN.
Import Qah Qmw QAl QU6 QTV Qek QdS.
Import Qqg.
Theorem optional_return_memory_frame {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,heap_ptr_at z hp ->w2n hp<=w2n heap_limit ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z /\be t=be z /\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End Qakb.

Module QvR.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaL QJ Qat QN Qaf Qdq QaA Ql5 Qhk Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import QafO QdP Qfx Qae Qw0 QaN Qad Qan Qaf.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Import Qajw Qaka QAl.
Local Opaque guestAst guest_table tx_heap_env.
Import Qakb.
Lemma ext_return_code_memory {F} root (start ex ef:state 64 F) target ev:
reached root start ext ex ->code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\reached root start opttail after /\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup /\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
has_word lookup(strlit "addr")target /\state_frame ef=state_frame codefin /\
(forall low,mapped ex ->allocated_through low(globals ex) ->allocated_through low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->
code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & acc & endget & endext & A & L & GetAt & Get & Post & Tail & ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in * end.
assert(B:has_word get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(function_body guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args & pc & ls & rt & v & z & last & Args & Lk & OptAt & Body & _).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in * end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(after & Mark & OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
assert(Ac:has_word caller(strlit "addr")target)by(unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual & f & locs & sh & cv & fin & lastc & Ar & Look & CodeAt & Code & TailAt & TailEnd & TailExit).
assert(Cc:code caller=guest_table)by(change(code endget=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller (panLang.Load One(panLang.Op asm.Add [Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as <-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(direct_return_frame _ _ _ _ TailEnd);reflexivity. }
split.
{ intros low M Floor;exact(tx_heap_env_sound low (strlit "get_account") account_heap_checked _ _ _ _ FirstLookup (dec_clock ex) endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(optional_return_block_slice get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(optional_return_memory_frame get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(code_row_from_account_return get endget hp acc M H Fit Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry owner tab stop O T Row).
Qed.
End QvR.

Module Qa0n.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaL QJ Qat QN Qaf Qdq QaA Ql5 Qhk Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaN Qajw QdP Qae Qad QhT QrJ QG QcU Qa0 Qbn QcI Qbm Qbx QaB.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import QAl.

Import QvR.
Theorem reached_system_code_memory {F}(start wrapper:state 64 F):
code start=guest_table ->reached QG.entry_call start system_route wrapper ->
exists sys mid ex ef target ev mark after,
reached QG.entry_call start system_body sys /\follows_route(seq_second::binding_tail::path_after_ext)system_body sys system_route wrapper /\evaluate(Ql5.fresh_tx_call,sys)=(None,mid) /\
state_frame ex=state_frame mid /\evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
has_word sys(strlit "target")target /\has_word mark(strlit "addr")target /\state_frame mark=state_frame mid /\evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
reached system_body sys (after_account_mark(function_body guestFn_get_account_optional)) after /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result /\
exists lookup codefin cv,reached system_body sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
(exists ready,reached system_body sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\state_frame ready=state_frame codefin) /\
(forall low,mapped ex ->allocated_through low (globals ex) ->allocated_through low (globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros C Site;destruct(recover_route _ _ _ _ _ _ system_prefix_to_out C Site)as(sys & At & Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::path_after_ext)
(Seq Ql5.fresh_tx_call system_after_new)sys system_route wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_root system_body sys) First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail)
mid system_ext_tail z)in Binding.
assert(Cm:code mid=guest_table)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ C _ _ At))end).
assert(Decl:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as EntryCall;destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one target_arg (eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached system_body sys (function_body guestFn_ext_code_of) entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(ext_return_code_memory _ entry entry fin target v (reached_root _ _) Cm eq_refl E)as(mark & after & result & suffixVal & lookup & codefin & cv & K & Same & Mark & LocalSuffix & Tail & LookupVisit & CodeRun & CodeKey & ExitFrame & Credit & Slice & Memory & Carry);
pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(function_body guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin)) in E;
pose proof(inner_exit_after_outer _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(lexical_clock _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:has_word sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold has_word;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End Qa0n.

Module Qc4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfs Qa0 Q1F.
Import Qfz Qb1 QdW.
Definition beacon_call:=match beacon_call_site with Seq p _=>p|_=>panLang.Skip end.
Definition after_beacon:=match beacon_call_site with Seq _ p=>p|_=>panLang.Skip end.
Definition beacon_args:=match beacon_call with panLang.Call _ _ args=>args|_=>[] end.
Example beacon_call_shape:beacon_call_site=Seq beacon_call after_beacon /\beacon_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")beacon_args.
Proof. split;reflexivity. Qed.
Lemma system_body_same_entry {F}(s t:state 64 F):code s=guest_table ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & H)|(p & u & E & Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(excluded_reach _ _ (proj1 header_excludes_system) q st _ _ (child_code _ _ _ _ C E) eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition after_beacon_return {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\
memory t=memory mid /\globals t=globals mid /\reached after_beacon t sysbody sys.
Theorem beacon_system_entry {F}(b sys:state 64 F):mapped b ->reached beacon_call_site b sysbody sys ->
exists en,reached beacon_call_site b sysbody en /\globals en=globals b /\memory en=memory b /\memaddrs en=memaddrs b /\(en=sys \/after_beacon_return en sys).
Proof.
intros M R;destruct beacon_call_shape as(S & A);rewrite S in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)]]].
- match goal with H:evaluate(beacon_call,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End Qc4.

Module QdN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfs Qa0 Q1F.
Import Qc4 Qb1 Qag Qcc Qb7.
Definition history_call_site:=checked_suffix "process_unchecked_system_transaction" after_beacon.
Definition choose_history_hash:=match after_beacon with Dec _ _ _ (Seq g _)=>g|_=>panLang.Skip end.
Definition history_hash_init:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:
after_beacon=Dec(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site) /\
excludes_site system_body_marker outside_system choose_history_hash=true /\read_only no_reads choose_history_hash=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma history_table_path {F}(s sys:state 64 F):mapped s ->reached after_beacon s sysbody sys ->
exists at_history,reached after_beacon s history_call_site at_history /\reached history_call_site at_history sysbody sys /\
memory at_history=memory s /\globals at_history=globals s /\memaddrs at_history=memaddrs s /\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S & No & Read);rewrite S in R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & E & Rest)];[discriminate Bad|];inversion E;subst.
destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(q & t & E2 & Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) choose_history_hash (set_var(strlit "lasth")val s) _ _ (proj1 M) No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(choose_history_hash,_)=(None,_) |- _=>pose proof(read_only_sound _ (@no_reads_sound F) _ Read (set_var(strlit "lasth")val s) _ _ (proj1 M) H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom & _ & Byte & _)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End QdN.

Module QcV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfs Qa0 Q1F.
Import Qfz Qb1 QdW.
Import Qc4 QdN Qac.
Definition after_system_return {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\state_frame t=state_frame mid /\clock t=clock mid /\reached (Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t /\reached tail t sysbody sys.
Theorem direct_system_entry {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en /\state_frame en=state_frame b /\(en=sys \/after_system_return args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached (Seq call q) b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition history_call:=match history_call_site with Seq p _=>p|_=>panLang.Skip end.
Definition after_history:=match history_call_site with Seq _ q=>q|_=>panLang.Skip end.
Definition history_args:=match history_call with panLang.Call _ _ args=>args|_=>[] end.
End QcV.

Module Qafa.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Theorem initialized_beacon_call_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b hdr bo,reached QG.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\block_output_layout b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_cleared_block_output input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & At & From & Bo & Low & Room & P & O & Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(output_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_table _ _ hdr bo Mb A Kept H)as Layout end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End Qafa.

Module Qapn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbc Qmg QJ Qaf QT QN Qaa QaWa Qnq QbiV Qay QG Qav QQ Qao Qbx Qac QaS Qly.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qew QdF Qns.
Local Abbreviation site:=block_creation.
Example block_before_fork_check:forallb(excluded_entry block_allocation_mark fork_startup)(functions guestAst)=true /\
init_spine block_allocation_mark fork_startup 13 main_body=true /\
snd(split_sequence 13 main_body)=Seq fork_call post_fork /\block_allocation_mark site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_creation_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached QG.entry_call start site s ->
exists u v ret last,reached QG.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last site s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main site s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal (@globals 64 F) Frame)|split;[exact Rest|exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qah Qcx Qew Qns Qnq QT QN QG QQ QJ Qay Qgh Qjr Qjl Qcl Qce QcK QbR Qan QaP Qjs ProtectedGlobal Qae QaN.
Example block_target_heap_checks:
forallb(excluded_entry block_allocation_mark Qce.writer_family)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine post_fork=true /\check_marks [] post_fork=true /\writes_other_heap post_fork=true /\
forallb(fun k=>keeps_key k after_fork_routine post_fork)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_creation_target {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->
List.In key system_target_globals ->allocated_target key s.
Proof.
intros M B At Member;destruct(block_creation_after_fork start s (proj1 M) At)as(en & mid & ret & last & Reach & Run & Globals & Post & C).
destruct(returned_fork_target start en mid key ret Member M B Reach Run)as(ptr & Ptr & Low & Floor).
destruct block_target_heap_checks as(Table & NoInit & Marks & Pure & All).
destruct output_floor_checks as(_ & Closed & _).
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Stable) & _) & _) & _) & _).
exists ptr;split.
- rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ C ((proj1(forallb_forall _ _))All key Member) Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(runtime_heap_floor post_fork last (w2n ptr+24) C _ block_allocation_mark Table Marks Pure _ _ _ Post (proj2(proj2(proj2 block_before_fork_check)))).
+ intros p u args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ change(allocated_through(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End Qapn.

Module Qrv.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import QwO Qbu Qb7 Qwq Qem QaL QbU Qax QbV.

Import Qwl Qdd QdF Qbb Qap Qab QcI QaN.
Import QdZ QamI QcT.
Import Qapn Qns Qnq QmV.
Definition target_functions key:=forallb(Qah.entry_ok key after_fork_routine)(functions guestAst).
Example target_functions_all:forallb target_functions system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_fields key:=keeps_key key after_fork_routine block_state_fields.
Example target_fields_all:forallb target_fields system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_attempt key:=keeps_key key after_fork_routine initialized_attempt_tail.
Example target_attempt_all:forallb target_attempt system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_not_bs key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb target_not_bs system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_not_heap key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb target_not_heap system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Lemma negb_target_neq a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qah.entry_ok functions keeps_key after_fork_routine block_state_fields initialized_attempt_tail system_target_globals.
Lemma system_target_frames key:List.In key system_target_globals ->
forallb(Qah.entry_ok key after_fork_routine)(functions guestAst)=true /\
keeps_key key after_fork_routine block_state_fields=true /\keeps_key key after_fork_routine initialized_attempt_tail=true /\
key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall target_functions system_target_globals)) target_functions_all key Member)|split;[exact((proj1(forallb_forall target_fields system_target_globals)) target_fields_all key Member)|split;[exact((proj1(forallb_forall target_attempt system_target_globals)) target_attempt_all key Member)|split;[exact(negb_target_neq key(strlit "bs") ((proj1(forallb_forall target_not_bs system_target_globals)) target_not_bs_all key Member))|exact(negb_target_neq key(strlit "heap_ptr") ((proj1(forallb_forall target_not_heap system_target_globals)) target_not_heap_all key Member))]]]].
Qed.
Lemma other_global_alloc_key (gs:fmap varname(v 64))key (hp bs:word 64):
key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End Qrv.

Module QrY.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import QwO Qbu Qb7 Qwq Qem QaL QbU Qax QbV.

Import Qwl Qdd QdF Qbb Qap Qab QcI QaN.
Import QdZ QamI QcT.
Import Qapn Qns Qnq QmV.
Import Qrv.
Definition older_system_target {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Theorem state_init_after_system_target {F}(start s t:state 64 F) ret key:
mapped start ->base_addr start=n2w sourceBase ->List.In key system_target_globals ->reached QG.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->older_system_target t key.
Proof.
intros M Base Member Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_creation_target start u key M Base Visit Member)as(ptr & W & Low & bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(system_target_frames key Member)as(Stable & Kept & _ & NB & NH).
exists bs,ptr;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(run_keeps_key _ _ Stable (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) Kept _ _ Init);cbn[snd];rewrite G,(other_global_alloc_key _ _ _ _ NB NH);exact W.
Qed.
End QrY.

Module QapW.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt QbV Qax Qp1 Qbc QG Qa1 Qlm Qao.
Import QcJ Qcb QcL Qbh Qch QcK Qcl Qaf.
Import QgV Qap QU Qhe QdV QcI QcU QdX.
Import QcC.
Import QdF Qwl.
Lemma before_block_nibble {F} a b(s u:state 64 F):List.forallb(excluded_entry block_allocation_mark before_database_calls)(functions guestAst)=true ->code s=guest_table ->
block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark before_database_calls a=true ->
reached(Seq a b)s block_creation u ->exists t,evaluate(a,s)=(None,t) /\reached b t block_creation u.
Proof.
intros Early C Off Clean Path;assert(Mark:block_allocation_mark block_creation=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem block_creation_nibble {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start block_creation u ->
exists buf,FLOOKUP(globals u)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals u).
Proof.
intros M Base Path.
assert(Early:List.forallb(excluded_entry block_allocation_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry block_creation u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_block_nibble first_initializer _ entry u Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_block_nibble sha_start _ a u Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_block_nibble sponge_start _ b u Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_block_nibble mpt_ssz_start _ c u Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_block_nibble mpt_start _ d u Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & Within & _ & Table).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ block_allocation_mark (proj2 block_record_floor_checks) Marks Writes Floor block_creation u T5 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exists buf;split;[rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End QapW.

Module QJa.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import QwO Qbu Qb7 Qwq Qem QaL QbU Qax QbV.

Import Qwl Qdd QdF Qbb Qap Qab QcI QaN.
Import QdZ QamI QcT.
Import Qapn Qns Qnq QmV.
Import Qrv.
Import QrY QhY Qcb QapW Qhe.
Definition allocated_before_block {F}(s:state 64 F)key n:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+n<=w2n bs.
Theorem permanent_word_before_block {F}(start s t:state 64 F)ret key bytes allow:
mapped start ->reached QG.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
(forall u,reached QG.entry_call start block_creation u ->exists ptr,FLOOKUP(globals u)key=Some(ValWord ptr) /\allocated_through(w2n ptr+bytes)(globals u)) ->
forallb(Qah.entry_ok key allow)(functions guestAst)=true ->keeps_key key allow block_state_fields=true ->
key<>strlit "bs" ->key<>strlit "heap_ptr" ->allocated_before_block t key bytes.
Proof.
intros M Site Run Source Closed Kept NB NH;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Source u Visit)as(ptr & W & bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ptr;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(run_keeps_key _ _ Closed (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) Kept _ _ Init);cbn[snd];rewrite G,(other_global_alloc_key _ _ _ _ NB NH);exact W.
Qed.
Theorem state_init_after_nibble {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->allocated_before_block t nibble_key 64.
Proof.
intros M B At Run;apply(permanent_word_before_block start s t ret nibble_key 64 after_mpt_calls M At Run (fun u R=>block_creation_nibble start u M B R)(proj1 nibble_key_checked));[vm_compute;reflexivity|discriminate|discriminate].
Qed.
End QJa.

Module Qcd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdd.
Import QcN QsO QhN QcT QdZ QaV QdV Qbm QaA.
Import QrY Qrv QmX Qns Qnq Qew Qbr QkX.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Import QJa Qcb QhY Qhe.
Import Qaz.
Definition installed_key_address {F}(s:state 64 F):=
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)).
Theorem initialized_block_key_address input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_key_address _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run).
Qed.
Theorem initialized_system_key_address input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qcd.

Module QadD.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import QqB Qado Qb6.
Import Qfe Qa0 Qs2 Qqk.
Import QdP QhT.
Import QEj.

Import Qahe QagT Q3S Qbq QcI Qao.

Import QaiF QMp Qad2 QIN QsU.

Import Qgc Qw0 QaN Qaag Qlx QaI Qah QafO QaC QaiU QNm QaM Qbm.
Local Abbreviation row s owner tab stop:=(code_row_at s owner tab stop \/observed_code_row s owner tab stop).
Import Qh8 QjB.
Definition warm_alloc_calls:=Eval vm_compute in grow_preparation 10 [strlit "htab_new"].
Definition warm_alloc_member f:=existsb(fun g=>bool_decide(f=g))warm_alloc_calls.
Example warm_constructor_checks:forallb(Qah.entry_ok(strlit "ts")warm_alloc_member)(functions guestAst)=true /\
keeps_key(strlit "ts")warm_alloc_member(function_body guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaiV QaI.
Section Warm.
Context {F:Type}(msg owner tab stop:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Own:w2n owner+48<=w2n msg.
Hypothesis Tab:w2n tab+88<=w2n msg.
Hypothesis Top:w2n stop<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_through(w2n msg)(globals s) /\row s owner tab stop.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s system_route last ->row last owner tab stop.
Lemma warm_frame_store ds p addr e off:fixed_offset(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ E M)|split;[unfold has_word;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(code_row_older_memory s u msg owner tab stop);try assumption;[now rewrite G|intros a Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia) E))] end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)system_route_mark(DecCall bind sh(strlit "htab_new")args tail)system_route ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u Unique (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(More (set_var bind ret(set_locals(locals s)z)) last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) z (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(code_row_older_memory (set_locals ls(dec_clock s)) z msg owner tab stop);try assumption.
* exact(run_keeps_key _ _ (proj1 warm_constructor_checks) (function_body guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) (proj2 warm_constructor_checks) _ _ Run).
* intros a Low;eapply(fresh_table_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M P Hi ltac:(lia) Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame after_message_fields system_address_table_binding.
Proof.
change(warm_route_frame [binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip system_route)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last (_ & _ & _ & Row) (q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End Warm.
End QadD.

Module Qoj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdV QaV QcC Qcb Qdi.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_fresh_storage_workspace {F}(start sys:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists buf base,heap_ptr_at sys base /\w2n buf+64<=w2n base /\
forall p en,reached (function_body guestFn_process_unchecked_system_transaction)sys p en ->
FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ Reach)as Cs.
destruct(initialized_tail_storage_key start st M B Reach)as(buf & Buf & Floor).
assert(At:reached initialized_attempt_tail st QcC.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(observed_output_floor fresh_tx_site initialized_attempt_tail st sys QcC.fresh_tx_call (w2n buf+64) fresh_tx_writers_exclusion Cs (proj1(proj2 initialized_tail_checked)) Floor At eq_refl)as(base & Ptr & Older & Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
End Qoj.

Module Qakc.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import QqB Qado Qb6.
Import Qfe Qa0 Qs2 Qah Qqk.
Import QdP QhT.
Import QEj.

Import QagT Q3S Qbq QcI Qao.

Import QaiF QMp Qad2 QIN.
Import QaN QjB.
Import Qct1 Qm2 QaT.
Import QaiV Qoj Qbb Qahe QsU QAl QU6.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Definition ctor (env:bool):=if env then function_body guestFn_te_new else function_body guestFn_msg_new.
End Qakc.

Module QdaQ.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import QqB Qado Qb6.
Import Qfe Qa0 Qs2 Qqk.
Import QdP QhT.
Import QEj.

Import Qahe QagT Q3S Qbq QcI Qao.

Import QaiF QMp Qad2 QIN QsU.

Import Qgc Qw0 QaN Qaag Qlx Qah QafO QaC QaiU QNm QaM Qbm.
Import Qh8 QjB.
Import QaiV QaI.
Import Qakc Qoj QAl QU6.
Section BlockWarm.
Context {F:Type}(msg limit bs tab:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_through(w2n msg)(globals s) /\block_read_layout s limit bs tab.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s system_route last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:fixed_offset(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ E M)|split;[unfold has_word;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(block_read_owner_frame s u limit bs tab R);[now rewrite G|exact D|exact Byte|intros a Above Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia) E))] end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)system_route_mark(DecCall bind sh(strlit "htab_new")args tail)system_route ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u Unique (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(More (set_var bind ret(set_locals(locals s)z)) last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) z (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(block_read_owner_frame (set_locals ls(dec_clock s)) z limit bs tab R);[|exact D|exact Byte|].
* exact(run_keeps_key _ _ (proj1 Qoj.block_pointer_after_init) (function_body guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) eq_refl _ _ Run).
* intros a Above Low;eapply(fresh_table_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M P Hi ltac:(lia) Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame after_message_fields system_address_table_binding.
Proof.
change(warm_route_frame [binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip system_route)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row (q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End BlockWarm.
End QdaQ.

Module Qaig.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qafa Qc4 Qb1 Qfz.
Import QcU Qb6 QAl QTV.
Import Qaz Qcd QEj QdP QadD.
Import Qhk QhT.
Theorem initialized_beacon_key_table_or_return input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists first buf,reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)first /\FLOOKUP(globals first)sk_key=Some(ValWord buf) /\sponge_block_table first buf /\
(first=sys \/after_beacon_return first sys).
Proof.
intros D start Sys Cut Prev Saved;destruct(initialized_beacon_call_table input ctxt s0 k sys lower D Sys Cut Prev Saved)as(b & hdr & bo & Visit & Next & Bo & Low & (hp & Ptr & End & Hi) & Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(beacon_system_entry b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & G & Mem & Dom & Which).
assert(T:sponge_block_table first hp)by(apply(sponge_block_table_frame b first hdr hp Tab ltac:(lia));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
assert(R:reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)first)by exact(reached_trans _ _ _ _ _ _ Visit At).
destruct(initialized_system_key_address input ctxt s0 k first _ first D R (reached_root _ _))as(owner & B & K).
destruct T as(bs & tab & Bs & Slot & Lo & Gap & Fit & _ & Tight & Empty);rewrite Bs in B;injection B as <-.
exists first,(block_key_address bs);split;[exact R|split;[exact K|split;[|exact Which]]].
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Lo|split;[exact Gap|split;[exact Tight|exact(conj Empty(conj Tight Empty))]]]]].
Qed.


Import QdaQ.
End Qaig.

Module QSO.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qafa Qc4 Qb1 Qfz.
Import QcU Qb6 QAl QTV.
Import Qaz Qcd QEj QdP QadD.
Import Qhk QhT.
Import Qaig Qi9.
Definition system_key_region(buf b:word 64)(len:N):=b=buf /\len=64.
Definition system_input_table {F}(s:state 64 F)(owner buf:word 64):=
88<=w2n buf /\exists bs tab,owned_block_read_layout s owner bs tab (system_key_region buf).
End QSO.

Module Q6L.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qafa Qc4 Qb1 Qfz.
Import QdN QcV Qac.
Import QSO Qi9 Q2W Qoj Qcd Qaz.
Definition system_table_state {F}(s:state 64 F):=exists hp buf,heap_ptr_at s hp /\FLOOKUP(globals s)sk_key=Some(ValWord buf) /\system_input_table s hp buf.
End Q6L.

Module Qcuz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qap QAl QQS.
Theorem block_mark_dispatch_words {F}(s t:state 64 F)buf bs block hp ret:
mapped s ->block_read_layout s buf bs block ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n buf+24<=w2n hp ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n buf<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M (Bs & Slot & Low & Gap & Fit & [Empty|Live]) H Hi Len Run.
- destruct(empty_block_read_frame s t bs block buf 20 24 ret M Bs Slot Empty Run)as(_ & _ & Keep);split;intros;apply Keep;lia.
- destruct(returning_block_mark s t bs block ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Addr & T & K & V & Call).
change(live_heap_table(state_frame s)buf block 20 24)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as((Lay & _) & _);pose proof Lay as((NF & NE & _) & KF & KE & _).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Lo:112<=w2n sponge_frontier)by(vm_compute;discriminate).
split;intros;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
+ refine(setter_segment_frame en fin block ks ns ord pos 20 24 (2*half) next hp key (n2w 1) rv buf (w2n hp-w2n buf) Me He ltac:(lia) Hi ltac:(lia) T K V _ ltac:(lia) ltac:(lia) ltac:(lia) _ Call a _).
* right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
* unfold table_outside_segment,segment_apart;repeat split;lia.
* unfold contained_word;lia.
+ eapply(public_set_high_cell en fin block hp ks ns ord pos 20 24 (2*half) next _ key rv Ready (proj1 Range)(proj2 Range) ltac:(lia) ltac:(lia) He ltac:(lia) Hi Me T V K (or_introl(or_introl eq_refl)) Call);assumption.
Qed.
End Qcuz.

Module QHm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qap QAl QQS.
Import QRR Qi9 QVy Qcuz.
Lemma enlarge_block_cap {F}(s:state 64 F)cap hp bs tab owns:
owned_block_read_layout s cap bs tab owns ->w2n cap<=w2n hp ->owned_block_read_layout s hp bs tab owns.
Proof.
intros(B & Slot & Low & Gap & Fit & Apart & Rows) More;split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split;[exact Apart|]]]]]].
destruct Rows as[(k & n & o & h & L & H & E & Min & Ak & An & Ao & End & Sep)|(k & n & o & h & pos & next & Sep & R & Range & Count & Min & Ak & An & Ao & End)].
- left;exists k,n,o,h;repeat first[split;[assumption|]|split;[lia|]];exact Sep.
- right;exists k,n,o,h,pos,next;repeat(split;[assumption|]);lia.
Qed.
Theorem owned_block_mark_words {F}(s t:state 64 F)cap bs tab hp ret owns:
mapped s ->owned_block_read_layout s cap bs tab owns ->w2n cap<=w2n hp ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall b n,owns b n ->88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->forall a,contained_word b n a ->memory t a=memory s a.
Proof.
intros M Shape Earlier Ptr Hi Run.
destruct Shape as(Bs & Slot & Low & Gap & Fit & Apart & Rows).
destruct(returning_block_mark s t bs tab ret (proj1 M) Bs Slot Run)as(en & fin & rv & actual & Entry & Exit & _ & T & K & V & Call).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
change((empty_owned_table(state_frame s)cap tab 20 24 owns \/owned_heap_table(state_frame s)cap tab 20 24 (separated_segments owns tab 24)))in Rows;rewrite <-Entry in Rows.
intros b n Seg Lo Min End a Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
destruct Rows as[(ks & ns & ord & half & L & Hd & E & Half & _ & _ & _ & _ & Sep)|(ks & ns & ord & half & pos & next & Sep & R & Range & Count & Half & _)].
- refine(setter_segment_frame en fin tab ks ns ord (n2w 0) 20 24 (2*half)(n2w 1) hp actual(n2w 1)rv b n Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo Min End (Sep b n Seg) Call a Cell).
left;split;[exact E|split;[exact Hd|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact L]]]].
- refine(setter_segment_frame en fin tab ks ns ord pos 20 24 (2*half)next hp actual(n2w 1)rv b n Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo Min End (Sep b n Seg) Call a Cell).
right;split;[unfold table_key_width;lia|split;[exact R|repeat split;intros;lia]].
Qed.
End QHm.

Module QavU.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qap Qcb.
Import QdA Qjb Qax QbP Qbb Qah QaP Qai Qdy Qay QiC QgZ QbN.
Example fresh_call_visible:
forallb(excluded_entry fresh_tx_site arena_family)(functions guestAst)=true /\
keeps_key(strlit "bs") after_init_name QcC.fresh_tx_call=true /\
forallb(Qah.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QavU.

Module Qbdk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QdA Qe4 QcO.
Theorem empty_account_mark_older_words {F}(s t:state 64 F) owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n heap_limit ->
stored_record_table s owner src frontier (Build_record_table 8 20 24 32) ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit (Slot & Sh & First) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)frontier src (record_key_size (Build_record_table 8 20 24 32))(record_stride (Build_record_table 8 20 24 32)) no_segments)in First;rewrite <-Entry in First.
destruct First as(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(empty_table_set_ready en fin src (n2w 1) (record_key_size (Build_record_table 8 20 24 32))(record_stride (Build_record_table 8 20 24 32)) ks ns ord
(n2w 0) cap (Word(n2w 1)) rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Lay Call)as(Gl & _).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord (n2w 0) (record_key_size (Build_record_table 8 20 24 32))(record_stride (Build_record_table 8 20 24 32)) cap (n2w 1) hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) Limit ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame (n2w 88) (w2n owner-88));unfold contained_word;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
Theorem live_account_mark_older_words {F}(s t:state 64 F) owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n heap_limit ->
leaf_table_slot s owner 8 src ->live_heap_table s frontier src 20 24 ->w2n src+88<=w2n frontier ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit Slot Live Sh Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(live_heap_table(state_frame s)frontier src 20 24)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as ((Lay & _) & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord pos 20 24 cap next hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) Limit ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame (n2w 88) (w2n owner-88));unfold contained_word;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
End Qbdk.

Module Qr2.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qfx QaD Qnn Qcf QJ QaL QQA QqN Qdq QaA Ql5 QaR Qac.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Lemma second_mark_reached_lookup {F} root (start s t:state 64 F) owner tab target ret:
reached root start optional_tail s ->code s=guest_table ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner 16 tab ->
root_known_empty s tab ->has_word s(strlit "addr")target ->
evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->
exists m z f v,has_word m(strlit "addr")target /\state_frame m=state_frame s /\evaluate(mark_read_call 8 "addr",m)=(None,z) /\reached root start (after_account_mark pre) z /\evaluate(after_account_mark pre,z)=(Some(panSem.Return v),f) /\state_frame t=state_frame f.
Proof.
intros At C G Field Empty K Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Final).
change(extra.OPT_MMAP(eval s)[record_table_load(strlit "ts")16;Var Local(strlit "addr")]=Some vs) in A.
cbn [extra.OPT_MMAP]in A;rewrite(record_table_loaded s _ owner 16 tab G Field)in A.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in A;rewrite K in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid val C Get)as Frame;
pose proof(empty_get_returns st mid tab target val C eq_refl eq_refl Empty Get)as -> end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(W:FLOOKUP(locals after)(strlit "w")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:has_word after(strlit "addr")target)by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn [evaluate_body eval]in Tail;rewrite W in Tail.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite W;reflexivity]. }
destruct(unary_forward_return root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db) Addr Tail)as(m & f & v & Pre & Key & E & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(z & Mark & Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qr2.

Module Qhw.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QaD QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM QY.
Import Qg5 QQi QPZ.
Import Qjq QCW.
Import QVx.

Import Qi7 Qeb Qb9.


Import Qnn Qbx.
Import Qdq QaA.
Import Ql5 QQA QqN.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import QjZ Qao.
Import Qb6 QaL.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem block_lookup_frame_reached_read {F} root (start s t:state 64 F) addr val:
reached root start block_lookup_tail s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_block_read before /\evaluate(after_block_read,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(Seq record_call after_block_read),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;exact Frame.
- change(evaluate(Seq record_call after_block_read,after)=(Some(panSem.Return val),last))in Tail.
destruct(returning_sequence record_call _ _ _ _ eq_refl Tail)as(before & Mark & End).
assert(SeqVisit:reached root start (Seq record_call after_block_read) after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_block_read before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:QJ.entry_call after (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K|auto]]]]].
Qed.
End Qhw.

Module Qa35.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdq QT QbV QdS QaN Qhn Qg2.
Definition mark_heap_helpers:=insertion_heap_helpers++[strlit "htab_set"].
Definition mark_heap_table:=fold_left add_arena_routine mark_heap_helpers allocator_only.
Example mark_heap_checks:
arena_check mark_heap_table (mark_read_call 8 "addr")=true /\
arena_check mark_heap_table (function_body guestFn_record_pre_state_read)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma mark_heap_credit {F} low p: arena_check mark_heap_table p=true ->
@credit_effect(allocated_through low) F p.
Proof.
intros Check;refine(credit_check_sound _ (unrelated_heap_floor low) _ _ _ Check).
exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) mark_heap_helpers
allocator_only (allocator_heap_floor low)).
Qed.
End Qa35.

Module Qbdl.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QcE QhE Qt1 QcO.
Import QqB.
Lemma first_account_mark_globals {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(QcC.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start QcC.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).
destruct(ProofBatch0049.QqB.confined_first_mark mark after owner hp src frontier (Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia) ltac:(lia) ltac:(cbv [record_offset];lia) Src Key Mark)as(Gl & SourceSlot & Live).
rewrite Gl;exact(f_equal (@globals 64 F) E).
Qed.
End Qbdl.

Module QOL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag Qbp QJ Qfx Qaf QQ Qat Qaa QaB.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Section ReadPrefix.
Variable allow:mlstring->bool.
Fixpoint find_read_prefix (mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if arithmetic_read_only allow a then find_read_prefix mark b else None
|DecCall _ _ f _ b=>if allow f then find_read_prefix mark b else None
|_=>None end.
Theorem reached_read_prefix {F} (Env:@read_env F allow) mark p target:
find_read_prefix mark p=Some target ->forall (s t:state 64 F) val,code s=guest_table ->
evaluate(p,s)=(Some(panSem.Return val),t) ->
memory_globals t=memory_globals s \/exists en last,reached p s target en /\evaluate(target,en)=(Some(panSem.Return val),last) /\
memory_globals en=memory_globals s /\memory_globals t=memory_globals last.
Proof.
induction p;intro Found;cbn[find_read_prefix]in Found;destruct(mark _)eqn:On in Found;
try (lazymatch type of Found with Some _=Some _=>injection Found as <-;intros entryState exitState valueOut CodeEntry EvalEntry;right;exists entryState,exitState;split;[apply reached_root|split;[exact EvalEntry|split;reflexivity]] end);
try (lazymatch type of Found with None=Some _=>discriminate Found end).
- destruct(arithmetic_read_only allow p1)eqn:Check in Found;[|discriminate Found].
intros s t val C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r|]u]eqn:One.
+ injection Run as -> <-;left;exact(arithmetic_read_only_sound _ Env p1 Check _ _ _ C One).
+ pose proof(arithmetic_read_only_sound _ Env p1 Check _ _ _ C One)as Data.
destruct(IHp2 Found u t val (eq_trans(evaluate_code_invariant _ _ _ _ One) C) Run)as[Same|(en & last & At & Tail & Before & After)].
* left;exact(eq_trans Same Data).
* right;exists en,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact One]|exact At]|split;[exact Tail|split;[exact(eq_trans Before Data)|exact After]]].
- rename s into shapeK;destruct(allow _)eqn:Check in Found;[|discriminate Found].
intros s t val C Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)as(vs & body & ls & rt & rv & z & u & Args & Lookup & _ & Call & Post & Tail & Exit).
rewrite C in Lookup.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Env _ Check vs body ls rt Lookup entry z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?q)=_=>set(bound:=q)in * end.
assert(B:memory_globals bound=memory_globals s)by exact Data.
assert(E:memory_globals t=memory_globals u)by exact(f_equal (@memory_globals F) Exit).
assert(Cb:code bound=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
destruct(IHp Found bound u val Cb Tail)as[Same|(en & last & At & Ev & Before & After)].
+ left;now rewrite E,Same,B.
+ right;exists en,last;split;[exact(reached_trans _ _ _ _ _ _ Post At)|split;[exact Ev|split;[exact(eq_trans Before B)|exact(eq_trans E After)]]].
Qed.
End ReadPrefix.
Definition code_key_binding(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "sk_make")|_=>false end.
Definition code_key_prefix:=match find_read_prefix (arithmetic_reader 8) code_key_binding (function_body guestFn_get_code) with Some p=>p|_=>Skip end.
Example get_code_read_prefix:find_read_prefix (arithmetic_reader 8) code_key_binding(function_body guestFn_get_code)=Some code_key_prefix /\code_key_binding code_key_prefix=true.
Proof. vm_compute;split;reflexivity. Qed.
End QOL.

Module QFo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Definition after_code_insert:=match code_key_prefix with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Example code_insert_suffix:
code_key_prefix=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");Var Local(strlit "code_hash")](Seq(mark_read_call 40 "k")after_code_insert) /\
arithmetic_read_only(arithmetic_reader 8)after_code_insert=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initial_code_table_after_lookup {F}(s t:state 64 F)hp owner tab stop buf ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\(code_row_at t owner tab stop \/observed_code_row t owner tab stop).
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals t=globals s);exact Hp|left;exact(code_row_same_data _ _ _ _ _ R Data Dom)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(Gz & _)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at z hp);unfold heap_ptr_at;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0049.QqB.confined_first_mark u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap (conj Stop Hi) ltac:(change(48<=72);lia) Row Key Write)as(Gm & Slot & Live).
assert(Om:observed_code_row mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
split;[unfold heap_ptr_at;rewrite(f_equal snd All:globals t=globals mid),Gm;exact Hu|right].
apply(observed_code_same_data _ _ _ _ _ Om All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Write)as(_ & _ & Bm & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QFo.

Module Qi8.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Import Qap Qcb.
Import QdA Qjb Qax QbP Qbb Qah QaP Qai Qdy Qay QiC QgZ QbN.
Import QAl.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import words.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Import QcF Qe7 Qfp Qe4 Qgf QcE QhE Qt1 QcO.
Import QqB.
Import QdA Qbdk Qbdl Qs2 Qqk Qah.
Import QavU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QcN Qap.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s /\be t=be s /\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:
block_prefix_frame s t hp ->w2n limit<=w2n hp ->sponge_block_table s limit ->sponge_block_table t limit.
Proof.
intros(G & Dom & End & Mem) Fit L;apply(sponge_block_table_frame s t limit limit L (N.le_refl _) G Dom).
intros a Low High;apply Mem;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem fresh_call_block_frame {F}(start s t:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcC.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcC.fresh_tx_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\block_prefix_frame s t base.
Proof.
intros M B Site U P Time Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena fresh_tx_site start s QcC.fresh_tx_call lower (proj1 fresh_call_visible) fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(base & fp & sp & Ptr & Ord);pose proof(proj1 Ptr)as Hp.
destruct(fresh_tx_site_heap start s QcC.fresh_tx_call M B eq_refl Site)as(other & H & Low & Fit & Al).
change(heap_ptr_at s base)in Hp;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof Run as Whole.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & Look & Exec & _ & ->).
change(Some []=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(heap_transaction_record_tables en z base v Ms Hp (conj Low Fit) Exec)as(Ts & _)end.
exists base;split;[exact Hp|split;[exact Ts|]].
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- exact(run_keeps_key _ _ (proj2(proj2 fresh_call_visible)) (QcC.fresh_tx_call,s) (proj1 Ms) (proj1(proj2 fresh_call_visible)) _ _ Whole).
- intros a Lo End;lazymatch type of Exec with evaluate(_,?en)=_=>destruct(fresh_transaction_preserves en z v a Ms Exec base fp sp Ptr Ord End)as(h & _ & _ & _ & Keep);exact Keep end.
Qed.
Lemma first_account_mark_block_frame {F}(start sys mid mark after:state 64 F)target owner:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(QcC.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->
block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.

assert(At:reached QG.entry_call start QcC.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_record_geometry start sys mid M B At New)as(base & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
rewrite Tx in Ts;injection Ts as <-.
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).

destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (mark_read_call 8 "addr",mark) (proj1 Map) eq_refl _ _ Mark);reflexivity.
- apply(empty_account_mark_older_words mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
End Qi8.

Module QWL.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import QqB Qado Qb6.
Import Qfe Qa0 Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavU QdA Qbdk Qr2 Qhw Qa35 QaN Qbdl QdP QhT Qcb.
Import Qoj QFo QEj Qbv.
Import Qad2 Q3S.
Import QadD.
Import QAl QTV.

Import Qi8 QcN Qap.
Import QU6 Qi9 Q2W.
Lemma block_prefix_trans {F}(s t u:state 64 F)hp:
block_prefix_frame s t hp ->block_prefix_frame t u hp ->block_prefix_frame s u hp.
Proof.
intros(G & D & B & M)(G' & D' & B' & M');split;[congruence|split;[congruence|split;[congruence|intros a Lo Hi;rewrite M' by assumption;apply M;assumption]]].
Qed.
Lemma prefix_keeps_owned_block {F}(s t:state 64 F)owner cap bs tab owns:
block_prefix_frame s t owner ->w2n cap<=w2n owner ->owned_block_read_layout s cap bs tab owns ->owned_block_read_layout t cap bs tab owns.
Proof.
intros(G & D & B & M) Bound Rows;pose proof Rows as(_ & _ & Floor & _).
apply(block_middle_frame s t cap bs tab owns Rows G D B);intros a L H;apply M;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem two_marks_older_block_words {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(QcC.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at second hp ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock sys ->
heap_ptr_at sys owner /\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
assert(At:reached QG.entry_call start QcC.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_call_block_frame start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
split;[exact Ptr|intro Floor].
pose proof(first_account_mark_block_frame start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame (state_frame mark)(state_frame after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(block_prefix_trans sys mid second base FreshKeep F1)).
destruct(ProofBatch0049.QqB.confined_first_rows start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(heap_ptr_at(state_frame second)hp)in H;rewrite Frame in H;change(heap_ptr_at after hp)in H;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
apply(block_prefix_trans sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (mark_read_call 8 "addr",second)(proj1 Me) eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto) ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
apply(live_account_mark_older_words second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H|change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End QWL.

Module Qpt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Import QRR QWz.
Import Q6L QSO QHm QWL Qi8 QcC QaP Qai Qbb Qbv Qaf QG Qav Qbx.


Lemma block_table_fields_frame {F}(s t:state 64 F)hp bs tab owns:
owned_block_read_layout s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs+72<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->owned_block_read_layout t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Sep & Shape) G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(empty_header_transport s t hp hp tab _ _ _ Empty (N.le_refl _) Dom).
intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;apply(owned_table_word_frame s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qpt.

Module QMb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QZ QaC QaI QaZ QaA Qpt QU Q6L Qi9 Qae.
Open Scope N_scope.
Local Opaque evaluate.
Definition ancestor_addr (off:N):exp 64:=Op Add [Var Global(strlit "bs");panLang.Const(n2w off)].
Definition ancestor_frame (p:prog 64):=forall F(s t:state 64 F) bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")offset ->
w2n bs+72<=w2n a ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma ancestor_store off e:off<72 ->
(forall F(s:state 64 F)offset,has_word s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
ancestor_frame(panLang.Store(ancestor_addr off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(ancestor_addr off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[ancestor_addr eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(store_keeps_bindings _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia.
Qed.
Lemma ancestor_if g p q:ancestor_frame p ->ancestor_frame q ->ancestor_frame(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma ancestor_seq p q:ancestor_frame p ->ancestor_frame q ->ancestor_frame(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(seq_done _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B) ltac:(unfold has_word;rewrite L;exact O) Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.
Definition ancestor_prefix:=match function_body guestFn_track_ancestor_access with Seq p _=>p|_=>Skip end.
Lemma ancestor_prefix_frame:ancestor_frame ancestor_prefix.
Proof.
apply ancestor_if;[apply ancestor_seq|apply ancestor_if].
- apply(ancestor_store 56);[reflexivity|intros;eexists;reflexivity].
- apply(ancestor_store 64);[reflexivity|intros;eexists;eassumption].
- apply(ancestor_store 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma ancestor_return_frame {F}(s t:state 64 F) bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")off ->
w2n bs+72<=w2n a ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(returning_sequence ancestor_prefix (panLang.Return(panLang.Const(n2w 0))) s t v eq_refl Run)as(u & Stores & Tail).
destruct(ancestor_prefix_frame _ s u bs off a B O Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.
Import Qad.
End QMb.

Module QaAh.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaL QJ Qat QN Qaf Qdq QaA Ql5 Qhk Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaN Qajw QdP Qae Qad QhT QrJ QG QcU Qa0 Qbn QcI Qbm Qbx QaB.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import QAl.

Import QvR.
Import Qao5.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Definition checked_after_fresh:=match checked_body with Seq _ p=>p|_=>Skip end.
Definition checked_after_code:=match checked_after_fresh with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition checked_after_code_path:=[seq_second;binding_tail].
Theorem checked_invocation_code_entry {F}(start sys wrapper:state 64 F):
code start=guest_table ->reached QG.entry_call start checked_body sys ->follows_route forward_path checked_body sys forward_site wrapper ->
exists mid ex ef target ev mark after,
reached QG.entry_call start checked_body sys /\follows_route(seq_second::binding_tail::checked_after_code_path)checked_body sys forward_site wrapper /\evaluate(Ql5.fresh_tx_call,sys)=(None,mid) /\
state_frame ex=state_frame mid /\evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
has_word sys(strlit "target")target /\has_word mark(strlit "addr")target /\state_frame mark=state_frame mid /\evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
reached checked_body sys (after_account_mark(function_body guestFn_get_account_optional)) after /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result /\
exists lookup codefin cv,reached checked_body sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
(exists ready,reached checked_body sys checked_after_code ready /\follows_route checked_after_code_path checked_after_code ready forward_site wrapper /\state_frame ready=state_frame codefin) /\
(forall low,mapped ex ->allocated_through low (globals ex) ->allocated_through low (globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros C At Steps.
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::checked_after_code_path)
(Seq Ql5.fresh_tx_call checked_after_fresh)sys forward_site wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_root checked_body sys) First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]checked_after_code)
mid checked_after_code z)in Binding.
assert(Cm:code mid=guest_table)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ C _ _ At))end).
assert(Decl:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as EntryCall;destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one target_arg (eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached checked_body sys (function_body guestFn_ext_code_of) entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(ext_return_code_memory _ entry entry fin target v (reached_root _ _) Cm eq_refl E)as(mark & after & result & suffixVal & lookup & codefin & cv & K & Same & Mark & LocalSuffix & Tail & LookupVisit & CodeRun & CodeKey & ExitFrame & Credit & Slice & Memory & Carry);
pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(function_body guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin)) in E;
pose proof(inner_exit_after_outer _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(lexical_clock _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists mid,entry,fin,target,v,mark,after end.
assert(Tgt:has_word sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold has_word;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaAh.

Module QIO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qg5 Qi7 Qjb QcC Qdi Qaf Qax.
Import QAl QcN.
Import QbFD.
Definition separated_address_row {F}(s:state 64 F)(owner tab stop ct ce:word 64):=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\leaf_table_slot s owner 8 tab /\
w2n owner+72<=w2n tab /\w2n tab+88<=w2n ct /\w2n ct+88<=w2n ce /\w2n ce<=w2n stop /\
owned_heap_table s stop tab 20 24 (around_code ct ce).
Lemma separated_address_frame {F}(s t:state 64 F)owner tab stop ct ce:
separated_address_row s owner tab stop ct ce ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n stop ->(w2n a+8<=w2n ct \/w2n ce<=w2n a) ->memory t a=memory s a) ->
separated_address_row t owner tab stop ct ce.
Proof.
intros(Ts & Slot & O & T & C & H & ks & ns & ord & half & pos & next & Ex & Ready & Count & Twice & Min & Ak & An & Ao & End) G Dom Byte Same.
split;[rewrite G;exact Ts|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite Same;[exact(proj2 Slot)| | |left];rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia].
- split;[exact O|split;[exact T|split;[exact C|split;[exact H|]]]].
exists ks,ns,ord,half,pos,next;split;[exact Ex|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Count) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg len a Member (Lo & Hi).
pose proof Ready as((Lay & _) & _);pose proof(table_segments_fit s tab ks ns ord pos 20 24 (2*half) stop Lay End seg len Member)as Fits.
pose proof Lay as((NF & NE & _) & KF & KE & _).
destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;try lia;destruct Ex as[Before|After];first[left;lia|right;lia].
Qed.
End QIO.

Module QCX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdd.
Import QcN QsO QhN QcT QdZ QaV QdV Qbm QaA.
Import QrY Qrv QmX Qns Qnq Qew Qbr QkX.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Theorem initialized_block_target input ctxt s0 k st key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->List.In key system_target_globals ->older_system_target st key.
Proof.
intros D start Site Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_after_system_target start _ _ _ key M (declaration_base _ _ _ D) Member E Run).
Qed.
Theorem initialized_system_target_before_block input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->has_word sys(strlit "target")ptr ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(system_target_origin start sys ptr C Root Ptr)as(key & Member & Target).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_target input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(path_code _ _ C _ _ Visit)as Cs;destruct(system_target_frames key Member)as(Stable & _ & Kept & _).
rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From));exact B|exact Fit].
Qed.
End QCX.

Module QLr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN Qb76 Qaz Qbv.
Theorem initialized_storage_key_table input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->
exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\sponge_block_table st buf.


Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_table_before_key _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run)as(owner & lo & buf & G & Buf & Low & tab & stop & First & (Slot & Foot & Empty) & High & _).
destruct(state_init_after_sponge start _ _ _ M (declaration_base _ _ _ D) E Run)as(bs & Bs & Sb);rewrite G in Bs;injection Bs as <-.
exists buf;split;[exact Buf|exists owner,tab;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]]].
destruct(state_init_key_address _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run)as(bs & Bg & K);rewrite G in Bg;injection Bg as <-;rewrite Buf in K;injection K as Eq.
assert(T:empty_owned_table last buf tab 20 24 no_segments)by(apply(empty_header_transport _ _ _ buf _ _ _ _ Empty High eq_refl);reflexivity).
split;[exact T|rewrite <-Eq;split;[lia|exact T]].
Qed.
Import QeK QaV Qbr QdV Qbm.
End QLr.

Module QbO4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdd.
Import QcN QsO QhN QcT QdZ QaV QdV Qbm QaA.
Import QrY Qrv QmX Qns Qnq Qew Qbr QkX.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Import QJa Qcb QhY Qhe.
Import Qaz.
Definition installed_key_address {F}(s:state 64 F):=
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)).
Theorem initialized_block_key_address input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_key_address _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run).
Qed.
Import QCX QLr Qoj QcN.
Theorem initialized_target_before_fresh_heap input ctxt s0 k sys key owner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
has_word sys(strlit "target")key ->heap_ptr_at sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_storage_key_table input ctxt s0 k st D Visit)as(buf & Key & bs & tab & Bs & _ & _ & Gap & Fit & _).
destruct(initialized_system_target_before_block input ctxt s0 k sys key D Root Target)as(b & B & Older).
destruct(system_fresh_storage_workspace start sys M (declaration_base _ _ _ D) Root)as(h & base & H & Low & Stable).
pose proof(Stable _ _ (reached_root _ _))as Sk.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Safe & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as <-.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From)),Bs in B;injection B as <-.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End QbO4.

Module QbO5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import QVy Qdq.
Theorem second_mark_live_table {F}(s t:state 64 F) owner tab hp key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner 8 tab ->
88<=w2n owner ->w2n owner+72<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->
live_heap_table s hp tab 20 24 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
w2n key+27<=w2n tab ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord owner) /\leaf_table_slot t owner 8 tab /\live_heap_table t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Older Run.
destruct(returning_mark_read s t _ _ owner tab key (proj1 M) Bs Slot Key Run)as(en & fin & v & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
change(live_heap_table(state_frame s)hp tab 20 24)in Live;rewrite <-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,ready_routed_table en tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20).
{ apply(older_block_key en hp tab key Older ltac:(lia)). }
destruct(insert_live_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 Live He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl Qe Me T K V Body)as(stop & Stop & As_ & Limits & Lf).
exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (mark_read_call 8 "addr",s)(proj1 M) eq_refl _ _ Run);exact Bs.
- split;[|change(live_heap_table(state_frame t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell in *;rewrite <-Cell;change(memory(state_frame t)(owner+n2w 8)%w=memory(state_frame s)(owner+n2w 8)%w);rewrite Exit,<-Entry.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End);pose proof Ready as((Lay & _) & _);pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin tab ks ns ord pos 20 24 (2*half) next hp key (n2w 1) v owner 72 Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo ltac:(lia) ltac:(lia) _ Body _ _).
+ right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
+ unfold table_outside_segment,segment_apart;repeat split;lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbO5.

Module QaXE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Import QRR QWz.
Import Q2W.
Definition protected_system_regions (prior:word 64->N->Prop)(owner hp b:word 64)(n:N):=
prior b n \/block_middle owner hp b n.
Lemma protect_fresh_transaction {F}(s:state 64 F)owner hp bs tab prior:
owned_block_read_layout s owner bs tab prior ->
owned_block_read_layout s owner bs tab (protected_system_regions prior owner hp).
Proof.
intros(B & Slot & Low & Gap & Fit & Apart & Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n [P|(_ & _ & Above & _)];[exact(Apart b n P)|right;lia].
- destruct Rows as[(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)|(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)].
+ left;exists ks,ns,ord,half;repeat(split;[assumption|]).
intros b n [P|(_ & _ & Above & _)];[exact(Sep b n P)|].
pose proof Lay as((_ & NE & _) & _ & KE & _);unfold table_outside_segment;repeat split;right;lia.
+ right;exists ks,ns,ord,half,pos,next;split;[|repeat(split;[assumption|]);assumption].
intros b n [P|(_ & _ & Above & _)];[exact(Sep b n P)|].
pose proof Ready as((Lay & _) & _);pose proof Lay as((_ & NE & _) & _ & KE & _);unfold table_outside_segment;repeat split;right;lia.
Qed.
End QaXE.

Module QW7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Lemma empty_mark_byte_frame {F}(s t:state 64 F) row name owner tab stop key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->stored_record_table s owner tab stop row ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row) name,s)=(None,t) ->
unchanged_around_bytes s t (w2n tab) (w2n stop-w2n tab).
Proof.
intros M G (Slot & Fit & Empty) Key Run.
destruct(returning_mark_read s t _ _ owner tab key (proj1 M) G Slot Key Run)as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)stop tab (record_key_size row)(record_stride row)no_segments)in Empty;rewrite <-Entry in Empty.
destruct Empty as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
intros a Where;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
refine(empty_setter_outside en fin tab(n2w 1)_ _ ks ns ord(n2w 0)(2*half) _ rv Me T V Zero Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay Call a _).
destruct Where;[left|right];lia.
Qed.
Lemma owned_block_same_data {F}(s t:state 64 F)hp bs bt owns buf:
owned_block_read_layout s hp bs bt owns ->owns buf 64 ->memory_globals t=memory_globals s ->
memaddrs t=memaddrs s ->be t=be s ->owned_block_read_layout t hp bs bt owns.
Proof. intros L Buf Data D End;injection Data as Mem Gl;apply(owned_block_read_write s t hp bs bt owns buf 64 L Buf);try assumption;[rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity]. Qed.
Theorem owned_block_code_lookup_at {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns limit:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
owned_block_read_layout s limit bs bt owns ->owns buf 64 ->owns tab (w2n stop-w2n tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
owned_block_read_layout t limit bs bt owns.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout OwnBuf OwnTab Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(owned_block_same_data s t limit bs bt owns buf Layout OwnBuf Data Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(owned_block_same_data s en limit bs bt owns buf Layout OwnBuf Before De Be)as Le.
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(owned_block_storage_key entry z limit bs bt owns buf (ValWord key) Le OwnBuf Me Sk ltac:(pose proof(w2n_lt tab);lia) Make)as Lz;
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(Gz & _)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at z hp);unfold heap_ptr_at;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0049.QqB.confined_first_mark u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap (conj Stop Hi) ltac:(change(48<=72);lia) Row Key Write)as(Gm & Slot & Live).
change(owned_block_read_layout u limit bs bt owns)in Lz.
assert(Fr:=empty_mark_byte_frame u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm & _ & Bm & _).
assert(Lm:owned_block_read_layout mid limit bs bt owns)by(apply(owned_block_read_write u mid limit bs bt owns tab (w2n stop-w2n tab) Lz OwnTab);[rewrite Gm;reflexivity|exact Dm|exact Bm|exact Fr]).
assert(Om:observed_code_row mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
apply(owned_block_same_data mid t limit bs bt owns buf Lm OwnBuf All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
Theorem owned_block_code_lookup {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
owned_block_read_layout s hp bs bt owns ->owns buf 64 ->owns tab (w2n stop-w2n tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
owned_block_read_layout t hp bs bt owns.
Proof. exact(owned_block_code_lookup_at s t hp owner tab stop buf ret bs bt owns hp). Qed.
End QW7.

Module QaiW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Theorem address_row_after_get_code {F}(s t:state 64 F)hp owner tab stop buf ret addr limit:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
separated_address_row s owner addr limit tab stop ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
separated_address_row t owner addr limit tab stop.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply(separated_address_frame s t owner addr limit tab stop Layout);[now rewrite(f_equal snd Data:globals t=globals s)|exact Dom|exact Byte|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
assert(Le:separated_address_row en owner addr limit tab stop)by(apply(separated_address_frame s en owner addr limit tab stop Layout);[now rewrite(f_equal snd Before:globals en=globals s)|exact De|exact Be|intros;now rewrite(f_equal fst Before:memory en=memory s)]).
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(Gz & Around);
assert(Lz:separated_address_row z owner addr limit tab stop)by(apply(separated_address_frame entry z owner addr limit tab stop Le);[now rewrite Gz|exact(proj1(evaluate_invariants _ _ _ _ Make))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))|intros;apply Around;right;lia])end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at z hp);unfold heap_ptr_at;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0049.QqB.confined_first_mark u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap (conj Stop Hi) ltac:(change(48<=72);lia) Row Key Write)as(Gm & Slot & Live).
change(separated_address_row u owner addr limit tab stop)in Lz.
assert(Fr:=empty_mark_byte_frame u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm & _ & Bm & _).
assert(Lm:separated_address_row mid owner addr limit tab stop).
{ apply(separated_address_frame u mid owner addr limit tab stop Lz);[now rewrite Gm|exact Dm|exact Bm|].
pose proof(proj1(proj2 Row))as Fit;intros a _ _ W;apply Fr;destruct W;[left|right];lia. }
assert(Om:observed_code_row mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
apply(separated_address_frame mid t owner addr limit tab stop Lm);[now rewrite(f_equal snd All:globals t=globals mid)|now rewrite(proj2 Mt),(proj2 Mm)| |intros;now rewrite(f_equal fst All:memory t=memory mid)].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QaiW.

Module QaoA.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QG5 QIy Qbt QJ Qaf QQ QN QT QG.
Definition fixed_buffer f:=bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "key_to_nibbles").
Definition heap_query f:=account_writer f &&negb(fixed_buffer f).
Import QbG Qan Qab Qbo Qh1 Qbh QU Qao Qbt Qag.
End QaoA.

Module Qe3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Import Qjx Qcc Qbp QdP QG5 QbG QeX Qbt Qan Qaf Qag Qbo Qah Qh8.
Definition witness_writer f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition witness_buffer f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check:invariant_check pure_statement(call_frame_check witness_writer witness_buffer 16 16)after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition ws_names:=Eval vm_compute in grow_preparation 14 [strlit "ws_get_account_optional"].
Definition ws_member f:=existsb(fun g=>bool_decide(f=g))ws_names.
Example witness_ts_check:forallb(Qah.entry_ok(strlit "ts")ws_member)(functions guestAst)=true /\keeps_key(strlit "ts")ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition witness_word_sites {F}(s:state 64 F)(a:word 64):=
(forall p f args,witness_writer f=true ->calls_here p f args ->
preserves_invocation after_block_read s (tracked_word a(memory s a))p f args) /\
(forall p st f args b ls rt,reached after_block_read s p st ->calls_here p f args ->witness_buffer f=true ->
QJ.entry_call st f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock st))a).
Lemma witness_word_kept {F}(s t:state 64 F)a rv:code s=guest_table ->witness_word_sites s a ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C (Sem & Spatial) Run.
assert(P:preserves_phrase after_block_read s (tracked_word a(memory s a))after_block_read).
{ apply(invariant_check_sound after_block_read s (tracked_word a(memory s a)) (tracked_word_frame a (memory s a)) pure_statement (call_frame_check witness_writer witness_buffer 16 16));[| |exact witness_row_check].
- intros q Pure u o z Site In E _;apply(tracked_word_frame a (memory s a) u z);[|exact In].
exact(arithmetic_read_only_sound _ (@no_reads_sound F) q Pure u z o (path_code _ _ C _ _ Site) E).
- intros p f args Good Here;exact(checked_call_frame witness_writer witness_buffer 16 after_block_read s a C (memory s a) Sem Spatial 16 p f args Good Here). }
exact(P s _ t (reached_root _ _) eq_refl Run I).
Qed.
Theorem code_row_through_witness {F}(s t:state 64 F)owner tab stop rv:
mapped s ->code_row_at s owner tab stop ->
(forall a,(a=(owner+n2w 40)%w \/exists off,off<=80 /\a=(tab+n2w off)%w) ->witness_word_sites s a) ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->code_row_at t owner tab stop.
Proof.
intros M (Ts & (D & Handle) & Fit & Empty) Sites Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[rewrite(run_keeps_key (strlit "ts") ws_member (proj1 witness_ts_check) (after_block_read,s) (proj1 M) (proj2 witness_ts_check) _ _ Run);exact Ts|].
split;[split;[rewrite Dom;exact D|change(memory t (owner+n2w 40)%w=panSem.Word tab);rewrite(witness_word_kept s t _ rv (proj1 M)(Sites _ (or_introl eq_refl)) Run);exact Handle]|split;[exact Fit|]].
apply(empty_header_transport s t stop stop tab _ _ _ Empty (N.le_refl _) Dom).
intros off Bound;exact(witness_word_kept s t _ rv (proj1 M)(Sites _ (or_intror(ex_intro _ off(conj Bound eq_refl)))) Run).
Qed.
End Qe3.

Module QvO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh Qs1 QrF Qoi Qat Qad Qae QU Qce QbN Qbr QbA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Definition packet_alloc_bind name n tail:=DecCall name One(strlit "alloc")[Const(n2w n)]tail:prog 64.
End QvO.

Module Qp9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbo QbG QaG Qay Qh8 Qmx Qaf Qdg Qh2 QeT Qqt.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qg4 QbX Qe9 Qcr Qan QU.
Import QqL QjE QcF Qf0 Qq5 Qad Qae QQ Qab QZ.
Local Abbreviation deploy := (function_body guestFn_account_deployable).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition deploy_fields args:=matches_table transaction_reads args || matches_table block_reads args.
Definition foreign_deploy_set(p:prog 64):=match p with
|Call _ f args | DecCall _ _ f args _ =>named_setter f && negb(deploy_fields args)
|_=>false end.
Definition deploy_family:=Eval vm_compute in grow_preparation 14 [strlit "account_deployable"].
Definition deploy_member f:=existsb(fun g=>bool_decide(f=g))deploy_family.
Example deploy_set_sites_checked:
forallb(excluded_entry foreign_deploy_set deploy_member)(functions guestAst)=true /\
excludes_site foreign_deploy_set deploy_member deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qp9.

Module Qwb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmK Qp2 QgG Qay QnQ Qq4 Qan QbR Qe8 QeU Qad Qaf QbG Qcx.
Import QT Qbm QU QhL QgZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QiC QrF QvO Qv5 Qdy Qai QbN Qbh Qce Qax.



Example decoder_call_writers:forallb(excluded_entry decode_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_setup:forallb(excluded_entry decode_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_allocations:forallb(excluded_entry decode_site Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qwb.

Module QdaR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmK Qp2 QgG Qay QnQ Qq4 Qan QbR Qe8 QeU Qad Qaf QbG Qcx.
Import QT Qbm QU QhL QgZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaG QpE QaER Qau QGH Q13 QgO QcD Qa4 Qjw Qp8 Qm1 Qapm Qbt Qax.
Import Qy8 QLF QbFB QchB QbC Qse Qnt.
Theorem decoder_rlp_low_region {F}(s t:state 64 F) f args b ls sh r hp fp sp:
List.In f decoder_rlp_names ->mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\ unchanged_below s t(w2n hp).
Proof.
intros In M Ptr Ord (vs & Args & L & Tick) Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;
exact(safe_caught_callee_sound 15 _ ((proj1(forallb_forall _ _))decoder_rlp_errors _ In) _ _ _ _ L en t ex (proj1 M) Run). }
assert(F0:QpE.framed en en hp fp sp) by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(full_framed vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & (Dom & Endian & Low) & Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold ordered_arenas in Ord;lia]].
- destruct(item_framed vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & (Dom & Endian & Low) & Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold ordered_arenas in Ord;lia]].
- assert(Fn:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh))) by(rewrite(proj1 M);exact L).
pose proof(Qao.mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn Ls)as ->.
destruct(bounded_slices_frame en t hp fp sp v M Ptr Ord Run)as(count & _ & _ & Inc & P & O & Low & Hi);eexists;split;[exact P|split;[exact O|split;[|exact Low]]];lia.
Qed.
Lemma caught_item_low_region {F}(s t:state 64 F) hp fp sp r:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(caught_item,s)=(r,t) ->launch_flow r ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\ unchanged_below s t(w2n hp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold caught_item,catch_rlp_code in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b [ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as <- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
exact(decoder_rlp_low_region s z _ _ b ls sh _ hp fp sp (or_introl eq_refl) M Ptr Ord
(ex_intro _ vs (conj A(conj L Zero))) Body Logic.I).
- destruct(bool_decide _)in E.
+ destruct(FLOOKUP _ _)in E;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
exfalso;eapply fail_has_no_flow;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C).
+ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(safe_caught_callee_sound 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _ (or_introl eq_refl)) _ _ _ _ L (set_locals ls(dec_clock s)) z _ C Body).
Qed.
End QdaR.

Module QdaS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmK Qp2 QgG Qay QnQ Qq4 Qan QbR Qe8 QeU Qad Qaf QbG Qcx.
Import QT Qbm QU QhL QgZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QrF Qu5 QAg Qy8 Qh8 Qbc Qau QaT Qnt Qdj Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qu5 Q8t.
Import Qse Qab5 Qal3 QAg Qh8 Qbq QeP.
Import asm.
Import panLang.

Import Qab.
Import QcKt Qctz Qa1v Qal3 QZ.
Import QaoP.
Theorem bound_output_scan {F}(start s u:state 64 F) p xs b ls rt q out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
has_word(set_locals ls(dec_clock s))account_output_key out ->
reached b(set_locals ls(dec_clock s))q u ->lane_store q=true ->
exists x len,code x=guest_table /\reached balance_scan x q u /\has_word x account_output_key out /\w2n out+56<=scratchStart /\
eval x balance_length=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Output Visit Mark;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(lane_passed_guard en u q C Visit Mark)as(st & z & Region & Guard & Tail).
pose proof(path_code _ en C _ _ Region)as Cs;destruct(normal_balance_guard st z Cs Guard)as(-> & len & Len & Fit).
destruct scan_prefix_shape as(Shape & Clear & Reset & End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en clear_balance st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(initialized_output_site start s st p xs decoder_body ls rt clear_balance M Base At Here Enter ClearAt eq_refl)as(out' & Out & Ext).
assert(EntryOut:has_word st account_output_key out)by(unfold has_word;rewrite(decoder_output_local en st clear_balance C ClearAt eq_refl);exact Output).
unfold has_word in EntryOut,Out;rewrite EntryOut in Out;injection Out as <-.
destruct(lane_right _ _ _ _ _ Cs Clear Tail Mark)as(mid & Z & After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(lane_right _ _ _ _ _ Cm Reset After Mark)as(x & Init & Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached balance_scan x q u).
{ destruct(reach_first _ _ _ _ Last)as[(Eq & _)|(a & y & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(balance_scan,_)=_ |- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(excluded_reach _ _ no_nested_lane balance_done y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=account_output_key \/k=strlit "f1" -> FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k balance_reset=true /\framed k clear_balance=true) by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(framed_sound k balance_reset (proj1 Bind) mid x None Init Logic.I);exact(framed_sound k clear_balance (proj2 Bind) st mid None Z Logic.I). }
exists x,len;split;[exact Cx|];split;[exact Scan|split;[unfold has_word;rewrite Keep by(left;reflexivity);exact EntryOut|]].
split;[exact Ext|split;[rewrite(read_balance_length st x (Keep _ (or_intror eq_refl)));exact Len|exact Fit]].
Qed.
Lemma lane_body_range {F}(s t:state 64 F) e out len i dst:
code s=guest_table ->has_word s account_output_key out ->w2n out+56<=scratchStart ->
eval s balance_length=Some(ValWord len) ->has_word s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->
reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->
w2n out+8<=w2n dst /\ w2n dst+8<=w2n out+40.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_ & Body & _ & _ & End).
rewrite Body in At.
destruct(lane_decl_value _ _ _ _ _ _ _ At eq_refl)as(pos & Pos & Mid).
rewrite(position_value s len i Len I)in Pos;injection Pos as <-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in *.
assert(O:has_word mid account_output_key out) by(unfold mid,account_output_key,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:has_word mid(strlit "pos")pos) by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(lane_decl_value _ _ _ _ _ _ _ Mid eq_refl)as(lp & Lp & Seq).
change(eval mid lane_expr=Some lp)in Lp;rewrite(lane_value mid out pos O P)in Lp;injection Lp as <-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in *.
assert(Ptr:has_word entry(strlit "lp")ptr) by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,put_lane=Store(Var Local(strlit "lp"))rhs) by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(reach_first _ _ _ _ Seq)as[(Bad & _)|(a & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ More)as[(_ & Eq)|(a & z & Bad & _)];[symmetry;exact Eq|].
destruct Put as(rhs & Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(put_lane,_)=_ |- _=>
assert(Cz:code z=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C) end.
pose proof(excluded_reach _ _ no_nested_lane next_byte z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as <-.
assert(Small:w2n pos<32) by exact(position_fits len i Active Bound).
unfold ptr;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.

Theorem decoder_lane_range {F}(start s:state 64 F)p args b ls rt out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
has_word(set_locals ls(dec_clock s))account_output_key out ->
forall e u dst,reached b(set_locals ls(dec_clock s))(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst /\ w2n dst+8<=w2n out+40.
Proof.
intros M Base At Here Enter O e u dst Visit Read.
destruct(bound_output_scan _ _ _ _ _ _ _ _ _ out M Base At Here Enter O Visit eq_refl)
as(x & len & Cx & Scan & Out & Ext & Len & Bound).
destruct(scan_iteration_origin x u _ out len Cx Out Len Scan eq_refl)as(entry & i & Ce & In & V & L & I & Active).
exact(lane_body_range entry u e out len i dst Ce V Ext L I Active Bound In Read).
Qed.
End QdaS.

Module Qwf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmK Qp2 QgG Qay QnQ Qq4 Qan QbR Qe8 QeU Qad Qaf QbG Qcx.
Import QT Qbm QU QhL QgZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QrF Qu5 QAg Qy8 Qh8 Qbc Qau QaT Qnt Qdj Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qse Qu5 Q8t.
Import QbFB QchB Qab5 QeX Qcc Qab QG5 Qa4 Qbt QbC Qlx Qjx Qbp Qag Qax.
Import panLang.
Import QbS Qaot QdaR QdaS QpG Qbbw Qlo Qa8 QLF Qp8 Qjw.
Definition older_room {F}(s:state 64 F)(a:word 64):=exists hp fp sp,arena_pointers s hp fp sp /\ ordered_arenas hp fp sp /\w2n a+8<=w2n hp.
Lemma older_room_globals {F}(u z:state 64 F) a:globals z=globals u ->older_room u a ->older_room z a.
Proof. intros G(hp & fp & sp & P & O & B);exists hp,fp,sp;split;[unfold arena_pointers in *;rewrite G;exact P|auto]. Qed.
Example memzero_evm_safe:evm_safe_callee 3(strlit "memzero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem older_decoder_flow_with_room {F}(start s t:state 64 F)p args b ls rt r addr out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key root_constants ->global_word start key) ->
let en:=set_locals ls(dec_clock s) in
has_word en account_output_key out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->older_room en addr ->
evaluate(b,en)=(r,t) ->finish_or_error r ->older_room t addr /\memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>older_room u addr /\ tracked_word addr(memory s addr)u).
assert(Same:forall u z,memory_globals z=memory_globals u ->P u ->P z).
{ intros u z E (Room & Cell);split;[exact(older_room_globals u z addr (f_equal snd E) Room)|exact(tracked_word_frame addr(memory s addr) u z E Cell)]. }
assert(KeepOut:forall q u,reached decoder_body en q u ->account_output_site q=true ->has_word u account_output_key out).
{ intros q u V G;unfold has_word;rewrite(decoder_output_local en u q C V G);exact Out. }
assert(Caught:preserves_phrase decoder_body en P caught_item).
{ intros u o z Visit [(hp & fp & sp & Ptr & Ord & Hi) Cell] E Good.
destruct(caught_item_low_region u z hp fp sp o (path_mapped _ en _ _ Ms Visit) Ptr Ord E Good) as(next & Pz & Oz & Inc & _ & _ & Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold tracked_word in *;rewrite Low by lia;exact Cell]. }
assert(Keep:preserves_phrase decoder_body en P decoder_body).
{ refine(invariant_check_sound decoder_body en P Same decoder_leaf decoder_rlp _ _ decoder_body decoder_plan).
- intros q Check;unfold decoder_leaf in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) _ Pure _ _ _ (path_code _ en C _ _ Visit) E) Prior). }
destruct q;try discriminate Action.
+ intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold decoder_store_class in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i & In & Eq);apply bool_decide_spec in Eq;subst e.
destruct(initialized_decoder_field_width start s u p args decoder_body ls rt i e0 val (proj1 M) Constants At Here Enter Visit V)as(w & ->).
rewrite(account_field_eval u out i (KeepOut _ _ Visit eq_refl))in D;injection D as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;pose proof(field_fits i In);rewrite frame_slot_offset in Eq by lia;lia.
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(scalar_rhs_value e0 u val Scalar V)as(w & ->);split;[|exact Logic.I];intro Eq;subst dst.
destruct(decoder_lane_range _ _ _ _ _ _ _ out M Base At Here Enter Out _ _ _ Visit D);lia. }
unfold P,tracked_word in *;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as <- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as <- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(misses_words_sound _ _ _ _ _ _ (Sep dst val D V) Put);exact(proj2 Prior).
+ destruct o as[[[dst|][[tag [key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
* apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(fail_has_no_flow u z _ o (path_code _ en C _ _ Visit) E Good).
* apply bool_decide_spec in Clear;rewrite Clear.
refine(preserves_plain_call _ _ P Same None _ _ eq_refl _).

intros u body loc sh o z Visit Prior Call E Good;pose proof(path_code _ en C _ _ Visit)as Cu.
destruct Call as(vals & Values & Lookup & T);rewrite Cu in Lookup.
pose proof Lookup as Saved;unfold lookup_code in Lookup;rewrite memzero_lookup_region in Lookup.
cbn[clear_balance_args extra.OPT_MMAP]in Values;rewrite(account_field_eval u out 8 (KeepOut _ _ Visit eq_refl))in Values;injection Values as <-.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;lazymatch type of E with evaluate(_,?st)=_=>exact(evm_safe_callee_sound 3 _ memzero_evm_safe _ _ _ _ Saved st z ex Cu E)end. }
split;[apply(older_room_globals u z addr);[lazymatch type of E with evaluate(_,?st)=_=>exact(memzero_keeps_globals st z _ Cu E)end|exact(proj1 Prior)]|].
unfold tracked_word; lazymatch type of E with evaluate(_,?st)=_=>pose proof(cleared_range st z (out+n2w 8)%w 32 v eq_refl eq_refl ltac:(change(64<18446744073709551616);lia)
ltac:(rewrite frame_slot_offset by lia;lia) E)as K end.
rewrite(K addr) by(left;rewrite frame_slot_offset by lia;lia);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold decoder_rlp in Name;apply existsb_exists in Name as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp & fp & sp & Ptr & Ord & Hi) Cell].
destruct(decoder_rlp_low_region u z f xs body loc sh o hp fp sp In (path_mapped _ en _ _ Ms Visit) Ptr Ord Call E Good)as(next & Pz & Oz & Inc & _ & _ & Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold tracked_word in *;rewrite Low by lia;exact Cell]. }
assert(Flow:launch_flow r)by(destruct r as[[| | | |v|tag err|event]|];exact GoodFlow || contradiction).
exact(Keep en _ t (reached_root _ _) (conj Arenas eq_refl) Run Flow).
Qed.

Theorem older_decoder_flow {F}(start s t:state 64 F)p args b ls rt r addr out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key root_constants ->global_word start key) ->
let en:=set_locals ls(dec_clock s) in
has_word en account_output_key out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->older_room en addr ->
evaluate(b,en)=(r,t) ->finish_or_error r ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
exact(proj2(older_decoder_flow_with_room start s t p args b ls rt r addr out
M Base At Here Enter Constants Out Floor Ext Arenas Run GoodFlow)).
Qed.

Theorem older_decoder_cell {F}(start s t:state 64 F)p args b ls rt ret addr out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key root_constants ->global_word start key) ->
let en:=set_locals ls(dec_clock s) in
has_word en account_output_key out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->older_room en addr ->
evaluate(b,en)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run.
exact(older_decoder_flow start s t p args b ls rt _ addr out M Base At Here Enter Constants Out Floor Ext Arenas Run Logic.I).
Qed.
End Qwf.

Module QasT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgG QaV QeP Qbn Qcy QaL Qag.
Definition after_open_site:=Seq preparation prepared.
Import Qbm QaDF QUl Qu0 QaP Qri Qai QbN QQ.
Import Parameters.
Theorem preparation_message_region {F}(start s:state 64 F) lower:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists msg,has_word s(strlit "msg")msg /\w2n msg+176<=scratchStart.
Proof.
intros M Base Prior Saved R Time;pose proof(proj1 M)as C.
destruct preparation_origins as(_ & B & D).
destruct checked_child_restore_parents as(_ & _ & _ & _ & _ & _ & _ & _ & A).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl)as(u & Ready & Step).
unfold after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
assert(T:lower<clock x).
{ match goal with R:evaluate(_,set_locals _ (dec_clock x))=(Some(panSem.Return _),?z) |- _=>
pose proof(evaluate_clock _ _ _ _ R)as Clock;change(clock z<=clock x-1)in Clock;change(lower<=clock z)in Time end.
match goal with H:QJ.entry_call x _ _ _ _ _ |- _=>destruct H as(_ & _ & _ & Tick);lia end. }
destruct(timed_root_message start x m C Open Vmsg)as(proc & Eq & Visit & Ptr & _).
exists m;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|].
apply(process_message_extent start proc m (lower+1) M (paired_earlier_constructors start (lower+1) M Base Prior Saved) ltac:(lia) Visit Ptr).
Qed.
End QasT.

Module QaBB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa Qbm QaV QbX Qay Qbh Qs1 QrF Qoi Qat Qad Qae QU Qce QbN Qbr QbA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QvO Qb6 Qch QuB Qcl QcK Qdx.
Lemma witness_sole_parent {F} mark parent (wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)after_block_read=true ->
mark after_block_read=false ->collect_sites(immediate_mark mark)after_block_read=[] ->code wrapper=guest_table ->
reached after_block_read wrapper q u ->mark q=true ->
exists x,reached after_block_read wrapper parent x /\child_run parent x q u.
Proof.
intros ((D & P) & Only & _) Good Off Empty C At Mark.
destruct(reached_incoming mark _ _ D P after_block_read wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C Visit Here)as I.
unfold guest_sites in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map (collect_decl(immediate_mark mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma witness_fresh_destination {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=packet_alloc_bind name n seq in
sole_parent mark seq ->sole_parent seqmark bind ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)after_block_read=true ->
excludes_site(disallowed_parent seqmark(immediate_mark seqmark))(fun _=>true)after_block_read=true ->
mark after_block_read=false ->seqmark after_block_read=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(excluded_entry allocmark Qce.writer_family)(functions guestAst)=true) ->
collect_sites(immediate_mark mark)after_block_read=[] ->collect_sites(immediate_mark seqmark)after_block_read=[] ->output_tail_floor_check after_block_read=true ->
tail<>call ->function_body guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=guest_table ->heap_ptr_at wrapper base ->
w2n base<=w2n heap_limit ->reached after_block_read wrapper call caller ->
exists dst,has_word caller name dst /\w2n base<=w2n dst /\w2n dst+n<=w2n heap_limit.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(witness_sole_parent mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(witness_sole_parent seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en & Alloc & Step).
destruct(observed_output_floor allocmark after_block_read wrapper en bind (w2n base) Table C FloorCheck (ex_intro _ base (conj Base (conj (N.le_refl _) Limit))) Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(path_code _ _ C _ _ Alloc)as Ce.
unfold bind,packet_alloc_bind in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(heap_ptr_at en dst)in Old;unfold heap_ptr_at in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Theorem hash_buffer_after_witness_entry {F}(wrapper caller:state 64 F)base:
code wrapper=guest_table ->heap_ptr_at wrapper base ->
w2n base<=w2n heap_limit ->reached after_block_read wrapper account_hash caller ->
exists dst,has_word caller(strlit "h")dst /\w2n base<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
apply(witness_fresh_destination wrapper caller base account_hash hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem decoded_account_after_witness_entry {F}(wrapper caller:state 64 F)base:
code wrapper=guest_table ->heap_ptr_at wrapper base ->
w2n base<=w2n heap_limit ->reached after_block_read wrapper decode_call caller ->
exists dst,has_word caller(strlit "a")dst /\w2n base<=w2n dst /\w2n dst+56<=w2n heap_limit.
Proof.
apply(witness_fresh_destination wrapper caller base decode_call decode_tail (strlit "a")56 decode_site decode_seq_mark decode_bind_mark);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
End QaBB.

Module Qb8y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe0 QrI Qbm QaV Qat.
Import panLang.
Import QmK Qp2 QgG.
Import Qs1 QadT QsM QdD QeE QaG Qa1 Qjw Qm1 Qp8 Qa4.
Import list.
Import extra.
Import QaaT QvO Qh1 Qbh Qao QY QG5 Qbt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan QgG Qbb Qoa Qay QbX Qpf Qp9 Qhe Qcb Qad QG QZ Qaa QQ Qc8 Qbh QU Qa8 QaG Qf0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qae Qwb QbS QrF Qai QbN Qse QpG QfE Qp2.
Import QhF Qwf QIy Qbt QG5 Qh1 QaS Qak QasT Qe0 Qax QZ Qad Qav.
Import SourceSemantics.
Import QsR QIy QG5 Qbt Qah Qco QY Qax Qa4 Qaa Qnh Q4Q Qjw Qan Qab.

Import QaBB Qb6.
Example only_witness_hash:forallb(excluded_entry other_dispatch_hash dispatch_member)(functions guestAst)=true /\excludes_site other_dispatch_hash dispatch_member after_block_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached after_block_read en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_witness_hash) _ _ _ _ C (proj2 only_witness_hash) At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.
Theorem witness_hash_older_cell {F}(start en:state 64 F)base addr p args initial:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n addr+8<=w2n base ->
w2n sponge_frontier<=w2n addr ->calls_here p(strlit "keccak256")args ->
preserves_invocation after_block_read en (tracked_word addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=word_points_to addr initial).
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(witness_hash_site en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
pose proof(marked_left_source _ _ _ _ _ _ (proj1 hash_sources) eq_refl (proj1 M) All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr") in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 6 _ hash_avoids_evm_error _ _ _ _ L (set_locals ls(dec_clock s)) t ex C Run). }
destruct(hash_buffer_after_witness_entry en s base (path_code _ _ (proj1 M) _ _ Root) Hp HiBase At)as(out & Out & Fresh & Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(source_account_hash_workspace start s account_hash M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n sponge_frontier<=scratchStart) by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64) by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)account_hash_args=Some vs)in A;cbn[account_hash_args extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
End Qb8y.

Module QaBC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe0 QrI Qbm QaV Qat.
Import panLang.
Import QmK Qp2 QgG.
Import Qs1 QadT QsM QdD QeE QaG Qa1 Qjw Qm1 Qp8 Qa4.
Import list.
Import extra.
Import QaaT QvO Qh1 Qbh Qao QY QG5 Qbt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qan QgG Qbb Qoa Qay QbX Qpf Qp9 Qhe Qcb Qad QG QZ Qaa QQ Qc8 Qbh QU Qa8 QaG Qf0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qae Qwb QbS QrF Qai QbN Qse QpG QfE Qp2.
Import QhF Qwf QIy Qbt QG5 Qh1 QaS Qak QasT Qe0 Qax QZ Qad Qav.
Import SourceSemantics.
Import QsR QIy QG5 Qbt Qah Qco QY Qax Qa4 Qaa Qnh Q4Q Qjw Qan Qab.

Import Qb6 QaBB Qch Qdx Qdy QfE.
Theorem witness_decoder_output {F}(start wrapper s:state 64 F) base p args b ls rt:
code start=guest_table ->reached QG.entry_call start after_block_read wrapper ->heap_ptr_at wrapper base ->w2n base<=w2n heap_limit ->reached after_block_read wrapper p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,has_word(set_locals ls(dec_clock s))(strlit "acct_out")dst /\ w2n base<=w2n dst /\ w2n dst+56<=w2n heap_limit.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(reached_trans _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:decode_site p=true) by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl C At Mark)as ->.
destruct(decoded_account_after_witness_entry wrapper s base (path_code _ _ C _ _ Wrapper) Hp Fit Within)as(dst & A & Low & End).
cbn[calls_here]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a"))) with (FLOOKUP(locals s)(strlit "a")) in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|auto].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal (fun opt=>match opt with Some (_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end)) in Lookup.
symmetry;exact Lookup.
Qed.

Theorem witness_decoder_arenas {F}(start wrapper s:state 64 F) base lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start after_block_read wrapper ->heap_ptr_at wrapper base ->w2n base<=w2n heap_limit ->
reached after_block_read wrapper decode_call s ->lower<=clock s ->
exists hp fp sp,arena_pointers s hp fp sp /\ ordered_arenas hp fp sp /\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:guest_arenas s).
{ refine(paired_source_arena decode_site start s decode_call lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl (reached_trans _ _ _ _ _ _ Wrapper Within) Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(observed_output_floor decode_site after_block_read wrapper s decode_call (w2n base) decoder_call_allocations (path_code _ _ (proj1 M) _ _ Wrapper) ltac:(vm_compute;reflexivity) (ex_intro _ base (conj Hp (conj (N.le_refl _) Fit))) Within eq_refl)as(h & H & L & _).
destruct A as(hp & fp & sp & V & O);destruct V as(Ptr & Fp & Sp).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem witness_decoder_older_cell input ctxt s0 k (en last:state 64 _) base a lower result site args initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n a+8<=w2n base ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->
calls_here site(strlit "decode_account_from_leaf")args ->
preserves_invocation after_block_read en (tracked_word a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
destruct(witness_decoder_output start en u base site args b ls rt (proj1 M) Root Hp Hi Visit Here Enter)as(out & Out & Low & End).
assert(Mat:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mat)as ->.
pose proof(reached_exit_clock _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas start en u base lower M (declaration_base _ _ _ D) U P Root Hp Hi Visit ltac:(lia))as(h & fp & sc & Ptr & Ord & Floor).
assert(Cell:memory t a=memory u a).
{ refine(older_decoder_flow start u t decode_call args b ls rt r a out M (declaration_base _ _ _ D) All Here Enter (installed_root_constants input ctxt s0 k D) Out ltac:(lia) ltac:(pose proof(w2n_lt heap_limit);lia) _ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold tracked_word in *;rewrite Cell;exact Prior.
Qed.
End QaBC.

Module Qia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdd.
Import QcN QsO QhN QcT QdZ QaV QdV Qbm QaA.
Import QrY Qrv QmX Qns Qnq Qew Qbr QkX.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Import QJa Qcb QhY Qhe.
Theorem initialized_block_nibble input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->allocated_before_block st nibble_key 64.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_after_nibble start _ _ _ M (declaration_base _ _ _ D) E Run).
Qed.
Theorem initialized_system_nibble_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p u ->allocated_before_block u nibble_key 64.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End Qia.

Module Qfg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe0 QrI Qbm QaV Qat.
Import panLang.
Import QhN Qao4 QnX Qa3 QgG Qbn.
Import Qaw3.
Import QaAH QtR.
Import SourceSemantics.
Import Qao QY Qce Qbv QaS QaoA QMp QdV Qbb Qcb Qhe Qpf Qab QIy Qqt QcU.
Import Qai.

Import Qb6 Qe3 QdP Qb8y QaBC QaBB Qs2 Qah.
Lemma witness_key_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached after_block_read en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy dispatch_member (proj1 dispatch_key_arguments)
after_block_read en p s C ltac:(vm_compute;reflexivity) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma witness_nibble_frame {F}(en s:state 64 F) site args b ls rt buf addr:
code en=guest_table ->reached after_block_read en site s ->calls_here site(strlit "key_to_nibbles")args ->
QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)nibble_key=Some(ValWord buf) ->
w2n buf+64<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here (vs & A & L & Tick) Buf Floor;pose proof(witness_key_args en s site args C At Here)as ->.
change(FLOOKUP(globals s)nibble_buffer=Some(ValWord buf))in Buf.
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key:forallb(Qah.entry_ok nibble_key ws_member)(functions guestAst)=true /\keeps_key nibble_key ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst guest_table.
Theorem initialized_witness_word input ctxt s0 k en last base nib a lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n a+8<=w2n base ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->witness_word_sites en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
split.
- intros p f args Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+ exact(witness_hash_older_cell start en base a p args (memory en a) M (declaration_base _ _ _ D) Root Hp Limit Room Sponge Here).
+ exact(witness_decoder_older_cell input ctxt s0 k en last base a lower result p args (memory en a) D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member (proj1 witness_nibble_key) _ _ _ _ C (proj2 witness_nibble_key) At))as K.
apply(witness_nibble_frame en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
Theorem initialized_witness_code_row input ctxt s0 k en last base nib owner tab stop lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->code_row_at en owner tab stop ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n owner+48<=w2n base ->w2n tab+88<=w2n base ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n owner ->w2n nib+64<=w2n tab ->
w2n sponge_frontier<=w2n owner ->w2n sponge_frontier<=w2n tab ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->code_row_at last owner tab stop.
Proof.
intros D start Root Row Hp Limit O T Nib NO NT SO ST U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(code_row_through_witness en last owner tab stop result (path_mapped _ _ _ _ M Root) Row);[|exact Run].
intros a Where;apply(initialized_witness_word input ctxt s0 k en last base nib a lower result D Root Hp Limit);try assumption;
destruct Where as[->|(off & B & ->)];rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
Qed.
End Qfg.

Module QaY2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdd.
Import QcN QsO QhN QcT QdZ QaV QdV Qbm QaA.
Import QrY Qrv QmX Qns Qnq Qew Qbr QkX.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe0 QrI Qbm QaV Qat.
Import panLang.
Import QhN Qao4 QnX Qa3 QgG Qbn.
Import Qaw3.
Import QaAH QtR.
Import SourceSemantics.
Import Qao QY Qce Qbv QaS QaoA QMp QdV Qbb Qcb Qhe Qpf Qab QIy Qqt QcU.
Import Qai.

Import Qb6 Qe3 QdP Qb8y QaBC QaBB Qs2 Qah.

Local Opaque guestAst guest_table.
Import QAl QU6 QTV Qfg Qcg Qdd.
Import Qqg.
Import Qia QCX Qao5 QmX QdV Qbb Qew.
Theorem checked_target_before_block input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->has_word sys(strlit "target")ptr ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(incoming_target_binding true start sys ptr C Root Ptr)as(site & caller & scope & key & rest & Visit0 & Here & Good & Arg & G).
destruct scope;[discriminate Good|];pose proof(permitted_system_global true key Good)as Member.
assert(Target:FLOOKUP(globals sys)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe (eq_refl:before_cut tail_marker system_body_marker safe_before_init (function_body guestFn_process_checked_system_transaction)=false) Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_target input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(path_code _ _ C _ _ Visit)as Cs;destruct(system_target_frames key Member)as(Stable & _ & Kept & _).
rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From));exact B|exact Fit].
Qed.
Import QJa Qcb QhY Qhe.
Theorem checked_nibble_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->
reached (function_body guestFn_process_checked_system_transaction)sys p u ->allocated_before_block u nibble_key 64.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe (eq_refl:before_cut tail_marker system_body_marker safe_before_init (function_body guestFn_process_checked_system_transaction)=false) Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Theorem checked_witness_heap_words input ctxt s0 k sys en t base bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->
reached (function_body guestFn_process_checked_system_transaction)sys after_block_read en ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->block_read_layout en base bs tab ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,heap_ptr_at t stop /\w2n base<=w2n stop<=w2n heap_limit /\block_read_layout t stop bs tab /\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Ce.
destruct(checked_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & Bo & Nib & Older).
pose proof L as(B & Slot & Low & Gap & Fit & Status);rewrite B in Bo;injection Bo as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(witness_word_kept en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en t (w2n base) rv Ce eq_refl eq_refl eq_refl (ex_intro _ base(conj Hp(conj(N.le_refl _) Hi))) Run)as(stop & H & Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(block_read_layout_larger t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(block_read_owner_frame en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(run_keeps_key _ _ (proj1 Qdd.block_pointer_after_init) (after_block_read,en) Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (after_block_read,en) Ce eq_refl _ _ Run).
Qed.
End QaY2.

Module QbKs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdV QaV QcC Qcb Qdi.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdd.
Import QcN QsO QhN QcT QdZ QaV QdV Qbm QaA.
Import QrY Qrv QmX Qns Qnq Qew Qbr QkX.
Local Opaque functions keeps_key Qah.entry_ok after_fork_routine forallb.
Import QJa Qcb QhY Qhe.
Import Qaz.
Import QCX QLr QcN.
Import QaY2 Qoj.
Theorem checked_fresh_storage_workspace {F}(start sys:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (function_body guestFn_process_checked_system_transaction) sys ->
exists buf base,heap_ptr_at sys base /\w2n buf+64<=w2n base /\
forall p en,reached (function_body guestFn_process_checked_system_transaction)sys p en ->
FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init (eq_refl:before_cut tail_marker system_body_marker safe_before_init (function_body guestFn_process_checked_system_transaction)=false) Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ Reach)as Cs.
destruct(initialized_tail_storage_key start st M B Reach)as(buf & Buf & Floor).
assert(At:reached initialized_attempt_tail st QcC.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(observed_output_floor fresh_tx_site initialized_attempt_tail st sys QcC.fresh_tx_call (w2n buf+64) fresh_tx_writers_exclusion Cs (proj1(proj2 initialized_tail_checked)) Floor At eq_refl)as(base & Ptr & Older & Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
Theorem checked_target_before_fresh_heap input ctxt s0 k sys key owner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->
has_word sys(strlit "target")key ->heap_ptr_at sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init (eq_refl:before_cut tail_marker system_body_marker safe_before_init (function_body guestFn_process_checked_system_transaction)=false) Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_storage_key_table input ctxt s0 k st D Visit)as(buf & Key & bs & tab & Bs & _ & _ & Gap & Fit & _).
destruct(checked_target_before_block input ctxt s0 k sys key D Root Target)as(b & B & Older).
destruct(checked_fresh_storage_workspace start sys M (declaration_base _ _ _ D) Root)as(h & base & H & Low & Stable).
pose proof(Stable _ _ (reached_root _ _))as Sk.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Safe & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as <-.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From)),Bs in B;injection B as <-.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End QbKs.

Module QcuA.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import Qado Qb6.
Import Qfe Qa0 Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavU QdA Qbdk Qr2 Qhw Qa35 QaN QdP QhT Qcb.
Import Qoj QFo QEj Qbv.
Import Qad2 Q3S.
Import QadD.
Import QAl QTV.

Import QcN Qap.
Import QU6 Qi9 Q2W.
Import QWL QqB Qbdl Qi8.
Lemma fresh_first_rows {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start QcC.fresh_tx_call sys ->
evaluate(QcC.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
exists owner hp src frontier, mapped after /\ 88<=w2n owner /\ w2n owner+72<=w2n src /\ w2n src+88<=w2n frontier /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\heap_ptr_at after hp /\
leaf_table_slot after owner 8 src /\live_heap_table after frontier src 20 24 /\
forall later,List.In later (List.tl tx_rows) ->record_offset later+8<=72 ->
exists tab stop,stored_record_table after owner tab stop later /\w2n frontier<=w2n tab /\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).
destruct(ProofBatch0049.QqB.confined_first_mark mark after owner hp src frontier (Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia) ltac:(lia) ltac:(cbv [record_offset];lia) Src Key Mark)as(Gl & SourceSlot & Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(mapped_preserved _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(ordered_row_member _ _ _ _ _ later Member More)as(tab & stop & Gap & Dst & Bound).
destruct(first_mark_keeps_later_row mark after owner hp src frontier tab stop (Build_record_table 8 20 24 32) later "addr" target
Map G H Low ltac:(lia) Gap (conj Bound(proj2 Limit)) Off Src Dst Key Mark)as(_ & Later).
exists tab,stop;auto.
Qed.
Lemma fresh_mark_globals {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start QcC.fresh_tx_call sys ->
evaluate(QcC.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).
destruct(ProofBatch0049.QqB.confined_first_mark mark after owner hp src frontier (Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia) ltac:(lia) ltac:(cbv [record_offset];lia) Src Key Mark)as(Gl & SourceSlot & Live).
rewrite Gl;exact(f_equal (@globals 64 F) E).
Qed.
Lemma fresh_mark_block_frame {F}(start sys mid mark after:state 64 F)target owner:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start QcC.fresh_tx_call sys ->
evaluate(QcC.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->
block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.

pose proof Root as At.
destruct(fresh_record_geometry start sys mid M B At New)as(base & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
rewrite Tx in Ts;injection Ts as <-.
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).

destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (mark_read_call 8 "addr",mark) (proj1 Map) eq_refl _ _ Mark);reflexivity.
- apply(empty_account_mark_older_words mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
Theorem fresh_two_marks_frame {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcC.fresh_tx_call sys ->
evaluate(QcC.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at second hp ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock sys ->
heap_ptr_at sys owner /\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
pose proof Root as At.
destruct(fresh_call_block_frame start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(fresh_mark_globals start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
split;[exact Ptr|intro Floor].
pose proof(fresh_mark_block_frame start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame (state_frame mark)(state_frame after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(block_prefix_trans sys mid second base FreshKeep F1)).
destruct(fresh_first_rows start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(heap_ptr_at(state_frame second)hp)in H;rewrite Frame in H;change(heap_ptr_at after hp)in H;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
apply(block_prefix_trans sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (mark_read_call 8 "addr",second)(proj1 Me) eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto) ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
apply(live_account_mark_older_words second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H|change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End QcuA.

Module Qb00.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import QqB Qado Qb6.
Import Qfe Qa0 Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavU QdA Qbdk Qr2 Qhw Qa35 QaN Qbdl QdP QhT Qcb Qap.
Import Qoj QFo QEj Qbv.
Import Qad2 Q3S.
Import QadD.
Import QcN QAl.
Import Qak Qav QIO QbFD Qa0n QbO4 QbO5.
Import SourceSemantics.
Local Opaque guestAst.
Import QWL Qi8.
Import QbKs QaAh QcuA Qao5.
Theorem checked_invocation_lookup_prefix input ctxt s0 k sys wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_checked_system_transaction)sys ->follows_route forward_path (function_body guestFn_process_checked_system_transaction)sys forward_site wrapper ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock wrapper ->
exists st fin rv lookup codefin cv ready (target owner tab ct ce cur:word 64),
reached QG.entry_call start(function_body guestFn_process_checked_system_transaction)sys /\
reached (function_body guestFn_process_checked_system_transaction)sys block_lookup_tail st /\
reached (function_body guestFn_process_checked_system_transaction)sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached (function_body guestFn_process_checked_system_transaction)sys checked_after_code ready /\follows_route checked_after_code_path checked_after_code ready forward_site wrapper /\state_frame ready=state_frame codefin /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin /\
heap_ptr_at st cur /\aligned 3 cur /\w2n cur<=w2n heap_limit /\
has_word sys(strlit "target")target /\ has_word st(strlit "addr")target /\heap_ptr_at sys owner /\clock wrapper<=clock sys /\code_row_at st owner ct ce /\separated_address_row st owner tab cur ct ce /\
(forall h,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\
forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\
(112<=w2n owner ->block_prefix_frame sys st owner) /\
(code_row_at fin owner ct ce ->code_row_at lookup owner ct ce) /\
(forall h lim bs bt,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->w2n lim<=w2n h ->block_read_layout fin lim bs bt ->
exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\block_read_layout lookup lim bs bt) /\
forall h,heap_ptr_at fin h ->w2n cur<=w2n h<=w2n heap_limit ->separated_address_row fin owner tab cur ct ce ->exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\separated_address_row lookup owner tab cur ct ce.
Proof.
intros D start AtSys Route U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_invocation_code_entry start sys wrapper (proj1 M) AtSys Route)as(mid & ex & ef & target & ev & mark & after & Root & Path & New & ExFrame & _ & Target & Key & E & Mark & FirstVisit & result & value & Tail & Time & lookup & codefin & cv & Look & Code & CodeKey & (ready & AtReady & ReadyPath & ReadyFrame) & Credit & Slice & Mem & Carry).
assert(FreshAt:reached QG.entry_call start QcC.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_first_rows start sys mid mark after target M B FreshAt New E Key Mark)as(owner & hp & src & frontier & Map & Low & Before & Sh & Lim & G & Hp & Slot & Live & Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes (List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w & endp & (Field & WriteFit & ks & ns & ord & half & Lay & Head & Empty & _) & Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & rv & z & Ent & Ev & Fr & Loc).
unfold has_word;rewrite Loc;exact Key. }
assert(C:code after=guest_table).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(state_frame mark)=guest_table);rewrite E.
change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ New);exact(path_code _ _ (proj1 M) _ _ Root). }
destruct(second_mark_reached_lookup _ after after result owner w target value (reached_root _ _) C G Field Empty Key' Tail)as(second & done_ & fin & rv & K & Frame & Run & DoneVisit & Rest & FinalFrame).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:heap_ptr_at second hp)by(change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(lexical_clock _ _ _ _ _ Path).
destruct(fresh_two_marks_frame start sys mid mark after second done_ target lower owner hp M B FreshAt New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base & Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr (List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct & ce & Later & Gap & Bound').
assert(Row:stored_record_table done_ owner ct ce cr).
{ apply(live_mark_keeps_later_row second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold table_key_width;lia|cbv[cr record_offset];lia|change(leaf_table_slot(state_frame second)owner 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live|change(stored_record_table(state_frame second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(reached_fresh_tx_records start sys mid M B Fresh New)as(o & h & Tx & Hmid & Align & Size & Ordered).
pose proof(fresh_mark_globals start sys mid mark after target M B FreshAt New E Key Mark)as Globals.
unfold heap_ptr_at in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as <-.
destruct(fresh_tx_site_heap start sys QcC.fresh_tx_call M B eq_refl Fresh)as(base & Ptr & Floor & _).
unfold heap_ptr_at in Ptr,Base;rewrite Ptr in Base;injection Base as <-.
assert(Older:w2n target+27<=w2n base)by(exact(checked_target_before_fresh_heap input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:leaf_table_slot second base 8 src)by(change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:live_heap_table second h src 20 24).
{ change(live_heap_table(state_frame second)h src 20 24);rewrite Frame;change(live_heap_table after h src 20 24).
destruct Live as(ks' & ns' & ord' & half' & pos' & next' & R & N & Count & Positive & Ak & An & Ao & End).
exists ks',ns',ord',half',pos',next';repeat first [exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(second_mark_live_table second done_ base src h target Ms Gs Slot2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Live2 Hs Align ltac:(lia) K ltac:(lia) Run)as(cur & Hcur & Al & Limit & Ts & Slot' & L).
assert(Ls:live_heap_table second frontier src 20 24)by(change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(second_mark_arrays_around_code second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia) Sh Gap Cf Bound' Ls Hs Align ltac:(lia) K ltac:(lia) Run)as(other & Hother & Own).
unfold heap_ptr_at in Hother,Hcur;rewrite Hcur in Hother;injection Hother as <-.
exists done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(inner_exit_after_outer _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+ destruct(returning_local_call second done_ None _ _ Run)as(pc & l & sh & r & z & Ent & Ev & Fr & Loc);unfold has_word;rewrite Loc;exact K.
+ assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,heap_ptr_at fin f ->w2n f<=w2n heap_limit ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))).
assert(Pr:heap_ptr_at result f)by(change(heap_ptr_at(state_frame result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n & Pn & FitsN & Tf & Df & Bf & Keep).
change(memaddrs lookup=memaddrs(state_frame fin) /\be lookup=be(state_frame fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(state_frame fin)a);rewrite <-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
* intro Rf;apply(Carry h base ct ce);[change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))|change(heap_ptr_at(state_frame ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(code_row_at(state_frame result)base ct ce);rewrite FinalFrame;exact Rf].
* split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++ change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root)).
++ change(heap_ptr_at(state_frame result)f);rewrite FinalFrame;exact Hf.
++ change(block_read_layout(state_frame result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))).
assert(Pr:heap_ptr_at result floorp)by(change(heap_ptr_at(state_frame result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr (proj2 Limits))as(next & Hn & OrderedEnd & Tsame & Dom & Byte & Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:separated_address_row result base src cur ct ce)by(change(separated_address_row(state_frame result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(separated_address_frame result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
End Qb00.

Module QaSA.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import QqB Qado Qb6.
Import Qfe Qa0 Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavU QdA Qbdk Qr2 Qhw Qa35 QaN Qbdl QdP QhT Qcb Qap.
Import Qoj QFo QEj Qbv.
Import Qad2 Q3S.
Import QadD.
Import QcN QAl.
Import Qak Qav QIO QbFD Qa0n QbO4 QbO5.
Import SourceSemantics.
Local Opaque guestAst.
Import QWL Qi8.
Import QaXE QbJ Qi9 QW7 Q2W QIO QaiW QFo.
Import QbKs QaAh Qb00 Qao5 QSO Q6L Qpt.
Lemma block_ownership_restrict {F}(s:state 64 F)hp bs tab (old small:word 64->N->Prop):
(forall b n,small b n ->old b n) ->owned_block_read_layout s hp bs tab old ->owned_block_read_layout s hp bs tab small.
Proof.
intros Sub(B & Slot & Low & Gap & Fit & Apart & Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[intros;apply Apart,Sub;assumption|]]]]]].
destruct Rows as[(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)|(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)].
- left;exists ks,ns,ord,half;repeat(split;[assumption|]);intros b n A;exact(Sep b n (Sub b n A)).
- right;exists ks,ns,ord,half,pos,next;split;[intros b n A;exact(Sep b n (Sub b n A))|repeat(split;[assumption|]);assumption].
Qed.
End QaSA.

Module QaEY.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfs Qa0 Q1F.
Import Qfz Qb1 QdW.
Import Qc4 QdN Qac.
Import QcV Q6L QMb QcC QaP Qai QaY.
Import QHm QaSA QaAh Qao5 QSO Qpt QWL QbKs Qi9 QRR.
Definition checked_code_guard:=match checked_after_code with Seq p _=>p|_=>Skip end.
Definition checked_alloc:=match checked_after_code with Seq _ p=>p|_=>Skip end.
Definition checked_forward:=match checked_alloc with DecCall _ _ _ _ p=>p|_=>Skip end.
Example forward_site_shape:forward_site=checked_forward.
Proof. vm_compute;reflexivity. Qed.
Lemma falling_code_guard {F}(s t:state 64 F):evaluate(checked_code_guard,s)=(None,t) ->t=s.
Proof.
change checked_code_guard with (If(Cmp asm.Equal(RField 1(Var Local(strlit "code")))(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 70)))Skip:prog 64).
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];[destruct(FLOOKUP _ _);[destruct(_ && _)%bool|];discriminate|congruence].
Qed.
End QaEY.

Module QlZ.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfs Qa0 Q1F.
Import Qfz Qb1 QdW.
Import Qc4 QdN Qac.
Import QcV Q6L Qpt QMb QcC QaP Qai QaY.
Definition history_ancestor_call:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[panLang.Const(n2w 1)].
Definition after_ancestor:=match after_history with Seq _ (Seq _ (Seq _ q))=>q|_=>Skip end.


Lemma skip_excluded_system_prefix {F}(s sys:state 64 F)p q:
Seq p q<>sysbody ->excludes_site system_body_marker outside_system p=true ->mapped s ->reached(Seq p q)s sysbody sys ->
exists mid,evaluate(p,s)=(None,mid) /\reached q mid sysbody sys /\reached(Seq p q)s q mid.
Proof.
intros Diff No M R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[congruence|].
inversion E;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (proj1 M) No Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[exact Rest|eapply reached_child;[constructor|exact E]]].
Qed.
End QlZ.

Module QbKt.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfs Qa0 Q1F.
Import Qfz Qb1 QdW.
Import Qc4 QdN Qac.
Import QcV Q6L Qpt QMb QcC QaP Qai QaY.
Import Qb4 Qbs QkP QaZ QWx QbB QaO QaF.








Lemma transaction_trace_clock {F}(s t:state 64 F)ds js:block_transactions s t ds js ->clock t<=clock s.
Proof.
intro Trace;induction Trace;[lia|].
match goal with H:evaluate(tx_iteration,dec_clock s)=(None,u) |- _=>pose proof(evaluate_clock _ _ _ _ H)as C end.
cbn[dec_clock set_clock clock]in C;lia.
Qed.
End QbKt.

Module Qqu.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfs Qa0 Q1F.
Import Qfz Qb1 QdW.
Import Qc4 QdN Qac.
Import QcV Q6L Qpt QMb QcC QaP Qai QaY.

Import QMb Qpt QlZ QbKt Qb4 Qa0 QaP Qai.
Definition withdrawal_stmt:prog 64:=panLang.Call(Some(None,None))(strlit "process_withdrawals")[Var Local(strlit "pl")].
Definition request_stmt:prog 64:=panLang.Call(Some(None,None))(strlit "process_general_purpose_requests")[].
Definition balance_index_write:=match tx_loop_tail with Seq p _=>p|_=>Skip end.
Definition after_request_stmt:=match tx_loop_tail with Seq _ (Seq _ (Seq _ (Seq _ (Seq _ q))))=>q|_=>Skip end.
Definition request_site:=Seq request_stmt after_request_stmt.
Definition withdrawal_tables {F}(start:state 64 F)lower:=forall s t,
reached QG.entry_call start withdrawal_stmt s ->evaluate(withdrawal_stmt,s)=(None,t) ->
lower<=clock t ->system_table_state s ->system_table_state t.




Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
End Qqu.

Module QapE.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA Qfs Qa0 Q1F.
Import Qfz Qb1 QdW.
Import Qc4 QdN Qac.
Import QcV Q6L Qpt QMb QcC QaP Qai QaY.
Import QaAh Qao5 QaEY QlZ.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Import Qqu Qax.
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Definition request_loop:=match Qcy.declaration_named(strlit "i")request_body with
|Some(Dec _ _ _ (Seq p _))=>p|_=>Skip end.
Section RequestPath.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.




Hypothesis M:mapped start.










End RequestPath.
End QapE.

Module Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfs Qa0 Q1F.
Import QacN Qfz QbF QfP.
Import Qf9 Qgv QaI QaC QZ QcD Qa0n QY QaD QapE.
Definition output_fields {F}(s:state 64 F) bo limit (fields:list(N*word 64)):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=limit /\allocated_through limit(globals s) /\
forall off v,List.In(off,v)fields ->off+8<=88 /\leaf_table_slot s bo off v.
Lemma output_fields_same {F}(s t:state 64 F)bo limit fields:
globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->output_fields s bo limit fields ->output_fields t bo limit fields.
Proof.
intros G W D (B & Gap & Floor & Fields);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros off v V;destruct(Fields _ _ V)as(Sz & Dom & Val);split;[exact Sz|split;[now rewrite D|unfold gas_cell;rewrite W;exact Val]].
Qed.
Lemma output_factory_fields {F} k(s t:state 64 F)args pc ls sh ret bo limit fields:
mapped s ->output_fields s bo limit fields ->QJ.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->output_fields t bo limit fields.
Proof.
intros M(Bo & Gap & Floor & Fields) Ent Run.
destruct(block_factory_frame k s t args pc ls sh ret limit (prior_words limit(memory s)) M Ent Floor ltac:(auto) ltac:(intros a L;reflexivity) Run)as(New & W).
split;[rewrite(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Ent Run)by auto;exact Bo|split;[exact Gap|split;[exact New|]]].
intros off v V;destruct(Fields _ _ V)as(Sz & Dom & Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold gas_cell;rewrite W;[exact Val|destruct Floor as(h & Ptr & Lo & Hi);rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia].
Qed.
Lemma output_fields_store_scalar {F}(s t:state 64 F)bo limit fields off e v:
output_fields s bo limit fields ->eval s e=Some(ValWord v) ->off<88 ->
(forall k x,List.In(k,x)fields ->k<>off) ->
evaluate(Store(gas_addr(strlit "bo")off)e,s)=(None,t) ->
output_fields t bo limit fields /\leaf_table_slot t bo off v.
Proof.
intros(Bo & Gap & Floor & Fields) V Bound Away Run;pose proof Floor as(h & Ptr & Lo & Hi).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ _ Bo) V Run)as(Dom & At & W).
destruct(store_keeps_bindings _ _ _ _ Run)as(_ & G);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[|split;[rewrite D;exact Dom|exact At]].
split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz & Dk & Val);split;[exact Sz|split;[now rewrite D|]].
unfold gas_cell;rewrite W;[exact Val|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);apply(Away k x X);lia].
Qed.
Lemma output_fields_store_above {F}(s t:state 64 F)bo limit fields off e:
mapped s ->output_fields s bo limit fields ->off<88 ->(forall k x,List.In(k,x)fields ->k<off) ->
evaluate(Store(gas_addr(strlit "bo")off)e,s)=(None,t) ->output_fields t bo limit fields.
Proof.
intros M(Bo & Gap & Floor & Fields) Bound Above Run;pose proof Floor as(h & Ptr & Lo & Hi).
destruct(store_keeps_bindings _ _ _ _ Run)as(_ & G);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz & Dk & Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dk|]].
unfold gas_cell;rewrite(store_above s t (gas_addr(strlit "bo")off) e (bo+n2w off)%w (w2n bo+off) M (gas_address_eval _ _ _ _ Bo));[exact Val| |exact Run|].
all:rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);pose proof(Above k x X);lia.
Qed.
End Qdr.

Module Qgk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfs Qa0 Q1F.
Import QacN Qfz QbF QfP.
Import Qba Qaj Qbn Qdr Qf9 QlZ Qa0n Qab QaC QY.
Lemma output_binding_on_system_path {F} k key args q (s sys:state 64 F):
mapped s ->outside_system(block_factory_name k)=true ->
let p:=DecCall key One(block_factory_name k)args q in reached p s sysbody sys ->
exists pc ls sh value fin,let mid:=set_var key(ValWord value)(set_locals(locals s)fin) in
QJ.entry_call s(block_factory_name k)args pc ls sh /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) /\
reached p s q mid /\reached q mid sysbody sys.
Proof.
intros M Allowed p R;unfold p in *;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(part & u & Edge & Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) H Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Rest)as Bad;discriminate Bad.
- match goal with H:shape_of ?v=One |- _=>destruct(shaped_one v H)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Rest]]].
Qed.
Definition output_pair_site key off (q:prog 64):=Seq(Store(gas_addr(strlit "bo")off)(Var Local key))q.
Lemma output_factory_pair {F}k key args off q(s sys:state 64 F)bo limit fields:
mapped s ->outside_system(block_factory_name k)=true ->off<88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
output_fields s bo limit fields ->
let body:=DecCall key One(block_factory_name k)args(output_pair_site key off q) in reached body s sysbody sys ->
exists mid value,reached body s q mid /\reached q mid sysbody sys /\output_fields mid bo limit fields /\leaf_table_slot mid bo off value.
Proof.
intros M Allow Bound Apart L body R.
destruct(output_binding_on_system_path k key args (output_pair_site key off q) s sys M Allow R)as(pc & ls & sh & value & fin & Ent & Call & At & Rest).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo limit fields)by(exact(output_factory_fields k s fin args pc ls sh (ValWord value) bo limit fields M L Ent Call)).
destruct(skip_excluded_system_prefix st sys (Store(gas_addr(strlit "bo")off)(Var Local key)) q ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M At) Rest)as(mid & StoreRun & Next & Visit).
destruct(output_fields_store_scalar st mid bo limit fields off (Var Local key) value Ls ltac:(apply bind_same) Bound Apart StoreRun)as(Kept & Slot).
exists mid,value;split;[eapply reached_trans;[exact At|exact Visit]|auto].
Qed.
Definition before_request_array:=match output_tail with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ q)))))=>q|_=>Skip end.
Lemma prepare_request_allocation {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo (w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists q,reached output_tail s before_request_array q /\reached before_request_array q sysbody sys /\output_fields q bo(w2n bo+88)[(64,n2w 0)].
Proof.
intros M Init R.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia) ltac:(intros j v [E|[]];apply (f_equal fst) in E;cbn in E;lia) Init R)as(a & _ & A & Ar & La & _).
destruct(output_factory_pair BlockAllocate (strlit "rcs") _ 32 _ a sys bo _ [(64,n2w 0)] (path_mapped _ _ _ _ M A) eq_refl ltac:(lia) ltac:(intros j v [E|[]];apply (f_equal fst) in E;cbn in E;lia) La Ar)as(b & _ & B & Br & Lb & _).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(64,n2w 0)] (path_mapped _ _ _ _ M AB) eq_refl ltac:(lia) ltac:(intros j v [E|[]];apply (f_equal fst) in E;cbn in E;lia) Lb Br)as(c & _ & C & Cr & Lc & _).
exists c;split;[eapply reached_trans;[exact AB|exact C]|auto].
Qed.
End Qgk.

Module QgD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfs Qa0 Q1F.
Import QacN Qfz QfP.
Import Qf9 QlZ Qa0n Qab QaC QY.
Import Qgk QbF Qb1 Qdr Qgv QaJ Qaj Qae Qad Qbx.
Import Qba.
Definition req_args: list(exp 64):=[Panop Mul[Const(n2w 8);Const(n2w 16)]].
Definition after_request_publish:=match before_request_array with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Local Abbreviation req_fields a:=[(56,a);(64,n2w 0)].
Lemma publish_request_array {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached before_request_array s sysbody sys ->
exists u arr,reached before_request_array s after_request_publish u /\reached after_request_publish u sysbody sys /\
w2n bo+88<=w2n arr /\output_fields u bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R;destruct(output_binding_on_system_path BlockAllocate (strlit "reqs") req_args (output_pair_site(strlit "reqs")56 after_request_publish) s sys M eq_refl R)as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockAllocate s fin req_args pc ls sh (ValWord value) bo _ _ M L Ent Run)as Kept.
destruct Ent as(vs & Args & Look & NZ);change(Some[ValWord(n2w 128)]=Some vs)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M) in Look;change(block_factory_name BlockAllocate)with(strlit "alloc")in Look;rewrite alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en fin (n2w 128) (ValWord value)(proj1 M) eq_refl Run)as(hp & H & Grow & Hi & Eq & _ & G)end;injection Eq as <-.
assert(End:w2n bo+88<=w2n value /\w2n value<=w2n heap_limit).
{ destruct L as(_ & _ & (base & Ptr & Bound) & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord value))in H;rewrite H in Ptr;injection Ptr as <-;exact Bound. }
set(next:=heap_next value(n2w 128))in *;specialize(Grow(proj2 End));change(w2n value+128<=w2n next)in Grow.
set(st:=set_var(strlit "reqs")(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n value+128)[(64,n2w 0)]).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists next;split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord next));rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(skip_excluded_system_prefix st sys (Store(gas_addr(strlit "bo")56)(Var Local(strlit "reqs"))) after_request_publish ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M At) Rest)as(u & Write & Next & Visit).
destruct(output_fields_store_scalar st u bo _ _ 56 (Var Local(strlit "reqs")) value Ls ltac:(apply bind_same) ltac:(lia) ltac:(intros j x [E|[]];apply (f_equal fst) in E;cbn in E;lia) Write)as((Bo & Bound & Floor & Fields) & New).
exists u,value;split;[eapply reached_trans;[exact At|exact Visit]|split;[exact Next|split;[exact(proj1 End)|]]].
split;[exact Bo|split;[exact Bound|split;[exact Floor|]]];intros j x [Pair|Old];[injection Pair as <- <-;split;[lia|exact New]|exact(Fields j x Old)].
Qed.
Lemma request_array_reaches_builder {F}(s sys:state 64 F)bo arr:
mapped s ->output_fields s bo(w2n arr+128)(req_fields arr) ->reached after_request_publish s sysbody sys ->
exists t,reached after_request_publish s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\output_fields t bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R.
set(tail:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(output_factory_pair BlockList (strlit "rls") _ 72 tail s sys bo _ (req_fields arr) M eq_refl ltac:(lia) ltac:(intros j x [E|[E|[]]];apply (f_equal fst) in E;cbn in E;lia) L R)as(u & _ & A & Rest & Lu & _).
destruct(skip_excluded_system_prefix u sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx"))) bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M A) Rest)as(t & StoreRun & Next & Visit).
exists t;split;[eapply reached_trans;[exact A|exact Visit]|split;[exact Next|]].
apply(output_fields_store_above u t bo _ _ 80 _ (path_mapped _ _ _ _ M A) Lu ltac:(lia) ltac:(intros j x [E|[E|[]]];apply (f_equal fst) in E;cbn in E;lia) StoreRun).
Qed.
End QgD.

Module QfQ.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QgH.
Import QeY QaA Qb1 QbF Qdr.
Definition outside_block_execution f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example builder_spine_checked:forallb(excluded_entry(before_call "bal_init")outside_block_execution)(functions guestAst)=true /\
checked_spine(before_call "bal_init")outside_block_execution output_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma same_builder_initialization {F}(s a b:state 64 F):code s=guest_table ->
reached output_tail s bal_initialization_site a ->reached output_tail s bal_initialization_site b ->a=b.
Proof. intros C A B;exact(spine_site_unique _ _ (proj1 builder_spine_checked) output_tail s a b bal_initialization_site (proj2 builder_spine_checked) C eq_refl A B). Qed.
End QfQ.

Module QgE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qa0 Q1F.
Import QiS Qa3 Qfz Qf9 Qd3 Qgj Qb4 QfJ Qax QaDb Qfs Qdy Qai QsZ Qiy QlA Qih.
Import Qb1 Qdr.
Lemma returning_bal_fields {F}(s t:state 64 F)bo limit fields:
mapped s ->guest_arenas s ->output_fields s bo limit fields ->evaluate(bal_call,s)=(None,t) ->output_fields t bo limit fields.
Proof.
intros M (hp & fp & sp & P & O) (Bo & Low & (floor & Ptr & End & Hi) & Fields) Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(builder_initialization en mid hp rv M (proj1 P)(proj1 O) Hi (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)as(buf & stop & Stop & Al & Lo & _ & Space & _ & _ & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,en) (proj1 M) _ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
intros off v V;destruct(Fields off v V)as(Sz & Dom & Word);split;[exact Sz|split;[change(memaddrs mid (bo+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom|]].
change(memory mid(bo+n2w off)%w=panSem.Word v);rewrite Mem;[exact Word|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QgE.

Module QcLN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeW QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgG QaV QeP Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU Qa0.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlo Qm2 Qaj QZ Qa8 QQ Qna Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoK.
Import Qn1.
Import Qj6 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy8 QiU QpE Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDl QvW Qdz Qbq.
Import QFQ QE9 Qfe QbG Qbo QEt QwI Qkd Qcv.
Import QF0 Qaa.
Import QbJ.
Import Qba Qau Qcf Qfp Qg3 QmU QmE QwB Qeb Qe7 Qgf Qi2 QcE Qad Qtl QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn0 QcR QfG.
Import Qrs.
Import Qg3 QmE.
Import QuT QaN Qgu.
Import QYr QhO QjB.


Import QXk Qab.
Import QsU Q2U.
Import Q3i QZE QaG QbU QdD QeE QlG QTS Qhf.
Import Q1w Qa1 QaZ Q0i Qgb.
Import QBt Qap.
Import Qng Qfi QZ QU QbQ.
Import asm.
Import Q3E QsB QaB QOz QUb.
Import QYe.
Import QZG Qfn.
Import Q4B.
Import QTT Qzj QIN Qo7.
Import QaA QcD.
Import Q6q.
Import Qc9.
Import Q6c Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q78 QtM.
Import Qgt Qbp Qcc Q6Z Q8r QjY.

Import Qgu QZ QcD.
Import Qd0 QSn QRa QRk.
Import QQg QcR.
Import QTC QaT.
Import QQM Qhf QgY.
Import QaXy Q6r Q9q.
Import Qoo QY QHL Qcur.
Import GasLimit.
End QcLN.

Module QdaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgY QaI Qcy QaC Qba QaM Qhf Qaj Q7O QaVe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QQM Qa3X QaYV.
Import QcKp QbUs QaBA Qab.
Import lemmas.
Lemma withdrawal_pointer_store {F}(s t:state 64 F)pl payload off n out:
has_word s(strlit "pl")pl ->has_word s(strlit "p")payload ->has_word s(strlit "o_wd")off ->
has_word s(strlit "nwd")n ->w2n pl+136<dimword 64 ->
evaluate(after_fixed_count,s)=(Some(panSem.Return out),t) ->memory t(pl+n2w 48)%w=panSem.Word(payload+off)%w.
Proof.
intros P Buf Off Count Fit Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & Write & Next).
assert(V:eval s(Op Add[loc "p";loc "o_wd"])=Some(ValWord(payload+off)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Buf,Off;change(Some(ValWord(payload+(off+n2w 0))%w)=Some(ValWord(payload+off)%w));now rewrite(proj1 WORD_ADD_0)).
destruct(stored_word s u _ _ _ _ (increment_eval _ _ _ _ P)V Write)as(_ & Word & _).
pose proof(proj1(store_keeps_bindings _ _ _ _ Write))as L.
assert(Keep:payload_suffix_frame 56 (match after_fixed_count with Seq _ q=>q|_=>panLang.Skip end)).
{ repeat first[apply payload_suffix_store;[lia|first[apply payload_scalar_op|apply payload_scalar_withdrawals]|]|apply payload_suffix_return]. }
assert(Pu:has_word u(strlit "pl")pl)by(unfold has_word;rewrite L;exact P).
assert(Nu:has_word u(strlit "nwd")n)by(unfold has_word;rewrite L;exact Count).
destruct(Keep F u t pl n out Pu Nu Fit Next)as(_ & _ & Frame);rewrite Frame;[exact Word|left;rewrite frame_slot_offset by lia;lia].
Qed.
Theorem decoded_withdrawal_span {F}(s t:state 64 F)pl payload len bal wd out:
code s=guest_table ->has_word s(strlit "pl")pl ->has_word s(strlit "p")payload ->has_word s(strlit "len")len ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->
w2n payload+w2n len<dimword 64 ->w2n pl+136<dimword 64 ->
evaluate(payload_nwd_call,s)=(Some(panSem.Return out),t) ->
exists rows count,memory t(pl+n2w 48)%w=panSem.Word rows /\memory t(pl+n2w 56)%w=panSem.Word count /\
w2n payload<=w2n rows /\w2n rows+44*w2n count<=w2n payload+w2n len.
Proof.
intros C P Buf L B W Ord Room Fit Run.
destruct(payload_withdrawal_result s t pl len bal wd out C P L B W Fit Run)as(_ & _ & Cnt & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Next & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B,W in Args;injection Args as <-.
rewrite C in Look;destruct(payload_withdrawal_lookup _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(fixed_list_count_answer st z (bal-wd)%w 44 val C eq_refl eq_refl ltac:(lia) Call)as Ans end.
subst val;lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(K:forall k x,k<>strlit "nwd" ->has_word s k x ->has_word b k x)by(intros k x Ne H;unfold b;apply bind_other;[congruence|exact H]).
exists (payload+wd)%w,(n2w(w2n(bal-wd)%w/44));split.
- exact(withdrawal_pointer_store b last pl payload wd (n2w(w2n(bal-wd)%w/44)) out (K (strlit "pl") _ ltac:(discriminate) P)(K (strlit "p") _ ltac:(discriminate) Buf)(K (strlit "o_wd") _ ltac:(discriminate) W) ltac:(unfold b;apply bind_same) Fit Next).
- split;[exact Cnt|];rewrite word_sub_w2n by(apply WORD_LS;lia).
rewrite w2n_n2w,N.mod_small by(pose proof(N.div_le_upper_bound (w2n bal-w2n wd)44 (w2n bal-w2n wd)ltac:(lia)ltac:(lia));lia).
assert(Sum:w2n(payload+wd)%w=w2n payload+w2n wd)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia).
rewrite Sum;pose proof(N.mul_div_le (w2n bal-w2n wd)44 ltac:(lia));lia.
Qed.
End QdaT.

Module Qcid.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgY QaI Qcy QaC Qba QaM Qhf Qaj Q7O QaVe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QaBA QQM Qa3X QaYV.
Import QbUs Qato QeV.
Import lemmas.
Import QcKq QaXy QJ Qaa Qad QbV QdS QaUj QaN Qae QQ Q9q.
Import QdaT.
Definition withdrawal_slice (mem:word 64->word_lab 64)(pl base len:word 64):=exists rows count,
mem(pl+n2w 48)%w=panSem.Word rows /\mem(pl+n2w 56)%w=panSem.Word count /\w2n base<=w2n rows /\w2n rows+44*w2n count<=w2n base+w2n len.
Theorem split_withdrawal_slice {F}(s t:state 64 F) pl hp base lo wd bal len out:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n pl+136<=w2n hp ->
has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
w2n base+w2n len<dimword 64 ->evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
withdrawal_slice(memory t)pl base len.
Proof.
intros M H Hi Room P Base Lo W B L O1 O2 Cap NoWrap E.
destruct(payload_split_result s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia) E)
as(arr & n & b & last & Small & Sizes & Where & (top & Top & Space) & Tx & Local & Mb & Frame & Run & Mem & Gl).
assert(Fit:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
assert(Pl:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr) by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(payload_transaction_fields b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia) Sizes Run)
as(u & Ptr & Count & Lens & Untouched & LocU & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->has_word s k w ->has_word u k w) by(intros k w Ne;unfold has_word;rewrite LocU,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End) as C1;pose proof(evaluate_code_invariant _ _ _ _ Run) as C2.
assert(C:code u=guest_table) by(rewrite <-C1,C2;exact(proj1 Mb)).
unfold withdrawal_slice;rewrite <-Mem;apply(decoded_withdrawal_span u last pl base len bal wd out C).
all:first[exact(Inherit (strlit "pl") pl ltac:(discriminate) P)|exact(Inherit (strlit "p") base ltac:(discriminate) Base)|exact(Inherit (strlit "len") len ltac:(discriminate) L)|exact(Inherit (strlit "o_bal") bal ltac:(discriminate) B)|exact(Inherit (strlit "o_wd") wd ltac:(discriminate) W)|assumption].
Qed.
End Qcid.

Module QdaU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgY QaI Qcy QaC Qba QaM Qhf Qaj Q7O QaVe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QaBA QQM Qa3X QaYV.
Import QaT Qau Qco.
Import QaEd QaC9 Qgu QawA Q3c.
Import Q6r Qboo QaI7 QJ Qaa.
Import QblK QaA Qbp Qgt Qag QQ.
Import QbxP QbxQ Qad Qae Qato QSb QiY QaXy QG.
Import lemmas.
Import QbxR QbJ8 QbUt Qcid.
Lemma checked_tail_withdrawals {F}(start s t:state 64 F) hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached QG.entry_call start payload_checked_tail s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n pl+136<=w2n hp ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->
has_word s(strlit "o_extra")extra ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->has_word s(strlit "o_bal")bal ->
has_word s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->
evaluate(payload_checked_tail,s)=(Some(panSem.Return out),t) ->withdrawal_slice(memory t)pl base len.
Proof.
intros Ms M Site H Hi Room P Base X Lo W B L A C D Cap NoWrap E.
destruct(returning_sequence checked_extra_guard _ _ _ _ eq_refl E) as(u & Check & Stores).
destruct(passed_ssz_guard_state s u _ (n2w 51)(proj1 M) Check) as(_ & ->).
destruct(return_after_store _ _ _ _ _ _ Stores) as(b & Ptr & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(z & Count & Run).
destruct(store_keeps_bindings _ _ _ _ Ptr) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Count) as(Lz & Gz).
assert(T:forall k w,has_word s k w ->has_word z k w) by(intros k w;unfold has_word;rewrite Lz,Lb;auto).
apply(split_withdrawal_slice z t pl hp base lo wd bal len out (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(unfold heap_ptr_at;rewrite Gz,Gb;exact H) Hi Room (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L) C D Cap NoWrap Run).
Qed.
Definition withdrawal_stage_result keys(p:prog 64):=forall F(start s t:state 64 F) hp scratch pl base len out,
mapped start ->mapped s ->reached QG.entry_call start p s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "len")len ->
w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->offset_locals_ready s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->withdrawal_slice(memory t)pl base len.
Lemma offset_withdrawal_result:withdrawal_stage_result payload_offset_names payload_offset_stage.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
set(v:=payload_word s);pose proof(ready_offset s payload_offset_names Vars) as Ready.
destruct(reached_payload_offsets start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u & R & Mu & Loc & Gl & A & B & C & D & Run).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
refine(checked_tail_withdrawals start u t hp pl base (v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold heap_ptr_at;rewrite Gl;exact H) Hi Room (T _ _ P)(T _ _ Base) _ _ _ _ (T _ _ L) A B (conj C D) Cap NoWrap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma declare_withdrawal_offset keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
withdrawal_stage_result(key::keys)p ->withdrawal_stage_result keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & V & Tail & ->);destruct(op_returns_word _ _ _ _ V) as(w & ->).
set(b:=set_var(strlit key)(ValWord w)s) in *.
assert(R:reached QG.entry_call start p b) by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:offset_locals_ready b(key::keys)).
{ intros nm [<-|K];[exists w;apply bind_same|];destruct(decide(key=nm)) as[->|Ne];[exists w;apply bind_same|].
destruct(Vars nm K) as(old & W);exists old;apply bind_other;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Room Sc Fit
(bind_other _ _ _ _ _ Npl P)(bind_other _ _ _ _ _ Np Base)(bind_other _ _ _ _ _ Nlen L) Cap NoWrap New Tail).
Qed.
Theorem withdrawal_offset_decls:withdrawal_stage_result [] payload_offset_decls.
Proof.
do 4 (apply declare_withdrawal_offset;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
apply(offset_withdrawal_result F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap);[|exact E].
intros k K;apply Vars;cbn [payload_offset_names List.In] in *;tauto.
Qed.

Import QbxR.
Import QbJ8 QeC.

Lemma withdrawal_setup_store a e p:withdrawal_stage_result [] p ->withdrawal_stage_result [](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap _ E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run);destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached QG.entry_call start p u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms (mapped_preserved _ _ _ _ Put M) R ltac:(unfold heap_ptr_at;rewrite Gl;exact H)
Hi Room ltac:(rewrite Gl;exact Sc) Fit (T _ _ P)(T _ _ Base)(T _ _ L) Cap NoWrap ltac:(intros k Bad;contradiction) Run).
Qed.
Lemma installed_withdrawal_setup:withdrawal_stage_result [] payload_record_setup.
Proof. apply withdrawal_setup_store,withdrawal_setup_store,withdrawal_offset_decls. Qed.
Theorem installed_withdrawal_slice {F}(start s t:state 64 F) hp scratch base len out:
mapped start ->mapped s ->reached QG.entry_call start payload_body s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->
evaluate(payload_body,s)=(Some(panSem.Return out),t) ->withdrawal_slice(memory t)hp base len.
Proof.
intros Ms M Site H Hi Sc Fit P L Cap NoWrap E.
destruct(returning_sequence payload_entry_guard payload_alloc_stage _ _ _ eq_refl E) as(u & Guard & Alloc).
destruct(passed_ssz_guard_state s u _ (n2w 50)(proj1 M) Guard) as(_ & ->).
assert(R:reached QG.entry_call start payload_alloc_stage s) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s (strlit "alloc")[panLang.Const(n2w 136)] pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(returned_bind_has_clock _ _ _ _ _ _ _ _ Alloc). }
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 136) val (proj1 M) eq_refl Call) as(ptr & Hp & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s ptr) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
set(top:=heap_next hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start payload_record_setup b) by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s |+ (strlit "heap_ptr",ValWord top)) by exact Gl.
apply(installed_withdrawal_setup F start b last top scratch hp base len out Ms (mapped_preserved _ _ _ _ Call M) Rb);
[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact L]|exact Cap|exact NoWrap|intros k Bad;contradiction|exact Run].
Qed.
End QdaU.

Module QcLO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgY QaI Qcy QaC Qba QaM Qhf Qaj Q7O QaVe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QaBA QQM Qa3X QaYV.
Import QaT Qau Qco.
Import QaEd QaC9 Qgu QawA Q3c.
Import Q6r Qboo QaI7 QJ Qaa.
Import QblK QaA Qbp Qgt Qag QQ.
Import QbxP QbxQ Qad Qae Qato QSb QiY QaXy QG.
Import lemmas.
Import QbxR.
Import QbJ8 QeC.
Import QbUt QbUu Qadm QAw QbJX Qab QaW Qah ProtectedGlobal.
Import GasLimit.
Import Qb0w QcLN Qbe2 Qbe3 QbJX Qoo QY.
Import QdaU Qcid.
Theorem binding_withdrawal_slice {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached QG.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->w2n raw+w2n n<dimword 64 ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
withdrawal_slice(memory t)pl raw n.
Proof.
intros M Site Si H Sc Low Room Hi Cap NoWrap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(input_payload_lookup _ _ _ _ _ Look) as[-> ->].
assert(Before:w2n(before_payload pl)+32=w2n pl) by(apply before_payload_end;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
pose proof(installed_withdrawal_slice start entry z pl scratch raw n val M Ms Visit H Hi Sc ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap NoWrap Call)as Slice.
destruct(installed_payload_hash_layout start entry z pl (before_payload pl) scratch raw n val M Ms Visit H Hi ltac:(lia) Sc
ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap Call) as(hp & Hz & Bound & -> & Layout).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b) in * end.
assert(Sib:has_word inst(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
pose proof(increment_eval inst(strlit "si")si(n2w 0) Sib) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word inst u _ (loc "pl") si pl Dest (bind_same _ _ _) Put) as(_ & W & Rest).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) payload_body eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
assert(Ru:reached QG.entry_call start input_fields u) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:has_word u(strlit "si")si) by(unfold has_word;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sz).
assert(Hu:heap_ptr_at u hp) by(unfold heap_ptr_at;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout)) as PlRoom.
assert(Keep:forall off,off+8<=136 ->memory last(pl+n2w off)%w=memory z(pl+n2w off)%w).
{ intros off In;set(cell:=(pl+n2w off)%w);assert(Acell:w2n cell=w2n pl+off)by(unfold cell;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
change(memory last cell=memory z cell);transitivity(memory u cell);[|exact(Rest cell ltac:(intro Eq;apply(f_equal w2n)in Eq;lia))].
apply(input_fields_frame F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
destruct Slice as(rows & count & X & Y & Span);exists rows,count;change(memory last(pl+n2w 48)%w=panSem.Word rows /\memory last(pl+n2w 56)%w=panSem.Word count /\w2n raw<=w2n rows /\w2n rows+44*w2n count<=w2n raw+w2n n).
rewrite !Keep by lia;auto.
Qed.
End QcLO.

Module QaWm.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat QaNK Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qow Qoo Qaj QlF QaC.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbxH Qak Qlm Qxl.
Import QHL QbOw QlN QbJZ Qb7P QaSv QaI Qae.
Import QbJ3 Qcuq Qadm QaL Q78 Qaj Qb7 QaiR QgY QaNK Qaf Qa5 Qab.
Local Opaque guestAst evaluate_decls.

Import QcLO Qcid.
Definition allocated_withdrawal_slice (mem:word 64->word_lab 64) (pl:word 64):=exists rows count,
mem(pl+n2w 48)%w=panSem.Word rows /\mem(pl+n2w 56)%w=panSem.Word count /\
sourceBase<=w2n rows /\w2n rows+44*w2n count<=w2n pl.
Theorem request_withdrawal_slice input start final base scratch:
mapped start ->request_decoder_view input start final base scratch ->sourceBase<=w2n base<=w2n heap_limit ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in allocated_withdrawal_slice(memory final)(heap_next si(n2w 96)).
Proof.
intros M (s & t & len & ret & Site & Run & Last & Np & Len & Si & Sc & Hp & Room & Away & Sep & Cap & Bytes) BaseLo si.
set(np:=(base+n2w 18)%w) in *;set(pl:=heap_next si(n2w 96)) in *;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap |- *.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site Run) as(v0 & t0 & V0 & R0 & E0 & Mem0).
destruct(op_returns_word _ _ _ _ V0) as(lo & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R0 E0) as(v1 & t1 & V1 & R1 & E1 & Mem1);destruct(op_returns_word _ _ _ _ V1) as(vh & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 E1) as(v2 & t2 & V2 & R2 & E2 & Mem2);destruct(op_returns_word _ _ _ _ V2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(C:mapped b) by exact(path_mapped _ _ _ _ M R2).
assert(L:has_word b(strlit "o_pl")lo) by(unfold b;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(V:has_word b(strlit "o_vh")vh) by(unfold b;apply bind_other;[discriminate|apply bind_same]).
assert(Q:has_word b(strlit "nlen")len) by(unfold b;repeat(apply bind_other;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64) by(pose proof(w2n_lt pl);lia).
destruct(checked_request_frame start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply bind_same) Q E2)
as(c & Rc & Ec & Lc & Gc & A & B & D & Keep).
destruct(checked_prefix_path _ _ _ _ payload_after_offset_check _ _ _ _ _ R2 E2) as(after & last & Path & _ & _ & _).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & _).
destruct(checked_request_payload b pre scratch lo vh rq len np si (proj1 C) Sc L V ltac:(apply bind_same) Q ltac:(lia) Room Cut) as(-> & Sl).
assert(Len44:44<=w2n len) by(change(w2n(n2w 44:word 64)) with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw) by(unfold np,raw;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w) in *.
assert(Args:extra.OPT_MMAP(eval c)payload_args=Some[ValWord raw;ValWord n]).
{ cbn [payload_args extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:has_word b(strlit "np")np) by(unfold b;repeat(apply bind_other;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44) by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44) by(rewrite <-Plus;apply frame_slot_offset;pose proof(w2n_lt si);lia).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc;change(has_word b(strlit "si")si);unfold b;repeat(apply bind_other;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite Gc;exact Sc).
assert(Hc:heap_ptr_at c pl) by(unfold heap_ptr_at;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32) by(change(w2n pl<=2952790016) in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
destruct(binding_withdrawal_slice start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia) Sep Cap Size ltac:(pose proof(w2n_lt pl);lia) Args Ec)as(rows & count & Ptr & Num & Low & End).
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in BaseLo;change(dimword 64)with 18446744073709551616;lia. }
exists rows,count;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);repeat split;try assumption;lia.
Qed.
Import QcLu Qax Qav.
Theorem installed_withdrawal_inputs input ctxt s0 k s t base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->heap_ptr_at s base ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in allocated_withdrawal_slice(memory t)(heap_next si(n2w 96)).
Proof.
intros D At Run H;destruct(installed_decoder_bytes input ctxt s0 k s t D At Run)as(b & scratch & Hb & Bytes).
unfold heap_ptr_at in H,Hb;rewrite H in Hb;injection Hb as <-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(installed_input_arenas (set_clock k s0)s M (declaration_base _ _ _ D) At)as(hp & fp & sp & (Hp & _) & Low & High & _).
rewrite H in Hp;injection Hp as <-.
exact(request_withdrawal_slice input (set_clock k s0)t base scratch M (proj2(decoded_request_view input (set_clock k s0)t base scratch M Bytes))(conj Low High)).
Qed.
End QaWm.

Module Qkf.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qa30 Qa1q QaNK QaSv Qa31 QaK5.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahw Qafz QlN Qabm Qaf9 QAw Qo7.
Import QaEf QaiS QahO QahN QafM Qahv Qlm Qly Qm3 Qnt.
Import Qbdj Qamv Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc QasE Qata Qah QaW QaZ.
Import Qbfc Qbfd Qatn QBt QaK5 Qato Qaqu QauM QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg6 Qand QanC QamX.
Import Qbg7 QbU Qap Qax.
Import Qbjf QhY Qah QaA.
Import Qbg8 QaY1 QaWk Qbg9 Qbr QcJ QaKo.
Import QaWm.
Lemma withdrawal_slice_transfer m1 m2 pl:
allocated_withdrawal_slice m1 pl ->(forall off,off=48 \/off=56 ->m2(pl+n2w off)%w=m1(pl+n2w off)%w) ->allocated_withdrawal_slice m2 pl.
Proof. intros(rows & count & Ptr & Num & Limits)Frame;exists rows,count;rewrite !Frame by auto;auto. Qed.
Import QbuH QhN.
Definition digit_workspace_before {F}(start:state 64 F)(si:word 64) :=
forall ws,heap_ptr_at(startup_mpt_state start)ws ->w2n ws+640<=w2n si.
Theorem setup_withdrawal_workspace input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,digit_workspace_before start si /\reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_withdrawal_slice(memory b)pl /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qav.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split.
{ intros ws Hw;destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)as(w & Hd & _ & lim & Hlim & Fits).
unfold heap_ptr_at in Hw,Hd;rewrite Hw in Hd;injection Hd as <-;rewrite Hp in Hlim;injection Hlim as <-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(installed_withdrawal_inputs input ctxt s0 k d c base D At Dec Hp)as Slice;apply(withdrawal_slice_transfer (memory c)(memory b)pl Slice).
intros off [->| ->];rewrite MemB;apply Saved;rewrite frame_slot_offset by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+ destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.

Qed.
End Qkf.

Module QbUL.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import QwO Qbu Qb7 Qem QaL QbU Qax QbV.

Import Qdd QdF Qbb Qap Qab QcI QaN.
Import QdZ QamI QcT.
Import Qapn Qns Qnq QmV.
Import Qrv.
Import QrY QhY Qcb QapW Qhe.
Import Qao Qau Qa1 Qaj QbKh Qfl Qbha Qch Qdx Qwl Qboy Qbr QeG QaWk Qwq.
Example state_init_checks_floor:output_tail_floor_check(function_body guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_record_after_floor {F}(s t:state 64 F)low rv:
mapped s ->allocated_through low(globals s) ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return rv),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs.
Proof.
intros M Floor Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t rv (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
destruct(observed_output_floor block_allocation_mark root s u block_creation low (proj2 block_record_floor_checks) (proj1 M) state_init_checks_floor Floor At eq_refl)as(bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last rv eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return rv),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|exact Before].
Qed.
Theorem setup_block_above_floor {F}(s u:state 64 F)high:
mapped s ->allocated_through high(globals s) ->reached code_database_tail s initialized_attempt_tail u ->
exists bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\high<=w2n bs.
Proof.
intros M Floor Path;rewrite state_setup_shape in Path.
destruct(setup_suffix (panLang.Call(Some(None,None))(strlit "state_init")state_setup_args) after_state_setup s initialized_attempt_tail u eq_refl (proj1 M) eq_refl Path eq_refl)as(z & Init & Rest).
pose proof(setup_tail_state z u (proj1(mapped_preserved _ _ _ _ Init M))Rest)as <-.
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(initialized_record_after_floor (set_locals ls(dec_clock s))mid high val M Floor Call).
Qed.
End QbUL.

Module QbuN.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qa30 Qa1q QaNK QaSv Qa31 QaK5.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahw Qafz QlN Qabm Qaf9 QAw Qo7.
Import QaEf QaiS QahO QahN QafM Qahv Qlm Qly Qm3 Qnt.
Import Qbdj Qamv Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc QasE Qata Qah QaW QaZ.
Import Qbfc Qbfd Qatn QBt QaK5 Qato Qaqu QauM QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg6 Qand QanC QamX.
Import Qbg7 QbU Qap Qax.
Import Qbjf QhY Qah QaA.
Import Qbg8 QaY1 QaWk Qbg9 Qbr QcJ QaKo.
Import QbFJ Qbox Qbl6 Qbrn Qbha Qboy QeG Qbb Qa2M.
Import QaWm Qkf QbUL.
Theorem initialized_setup_withdrawal_workspace input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start initialized_attempt_tail u ->
exists si pl (fin bs:word 64),digit_workspace_before start si /\has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\allocated_through(w2n fin)(globals u) /\allocated_withdrawal_slice(memory u)pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_withdrawal_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(withdrawal_slice_transfer (memory b)(memory u)pl Slice);intros off [->| ->];apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
End QbuN.

Module Qcie.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaUr QaY1 QbuJ Qek Qbb QaRw.
Import Qkf QcJ QaWm QbuN.
Theorem initialized_header_inputs input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr si pl key bs arr n,digit_workspace_before start si /\reached QG.entry_call start header_binding h /\
reached header_binding h (function_body guestFn_process_unchecked_system_transaction) sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_withdrawal_slice(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold has_word in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(system_scan_validates_header_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner & tab & B & _ & _ & Sep & End & _);rewrite Bs in B;injection B as <-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop & G & Lo & _);unfold heap_ptr_at in H;rewrite H in G;injection G as <-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as <-;lia]|].
split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qcie.

Module Qa2X.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QbUy Qfq Qbe9 QcN Qab Qak QG QaN Qav QxL QanM.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import QbxY Qcz Qau QaAf Qao.
Import Qa76 QbuB QbFE QHf QS9 Q7t QaZ QbQ.
Local Opaque guestAst guest_table evaluate.
Import Qb8b Qbg1 Qai QbuC.

Import QbBD Qbdi QchW QeB QaNP Qd5 Qb79 QafN QbbI Qbe9.
Import QaOM QaWj Qes QaJH QbBE Qb0Q.
Definition exact_pair (first second:word 64) : DescriptorPairCheck :=
{| accept_pair := fun _ p n => p=first /\ n=second |}.
Definition remembered_pair {F}(s:state 64 F)(slot first second:word 64):=
memory s slot=Word first /\memory s(slot+n2w 8)%w=Word second.
Lemma remember_as_descriptor {F}(s:state 64 F)slot h first second:
remembered_pair s slot first second <->
@tracked_indexed_descriptor_values (exact_pair first second) F s slot h 1.
Proof.
split.
- intros (P & N) j J;assert(j=0)by lia;subst j;exists first,second.
change(memory s(slot+n2w 0)%w=Word first /\memory s(slot+n2w 8)%w=Word second /\first=first /\second=second).
rewrite(proj1 WORD_ADD_0);auto.
- intros V;destruct(V 0 ltac:(lia))as(p & n & P & N & -> & ->).
change(memory s(slot+n2w 0)%w=Word first)in P;rewrite(proj1 WORD_ADD_0)in P;exact(conj P N).
Qed.
Lemma index_encoder_keeps_pair {F}(row st:state 64 F)key i slot first second:
code row=guest_table ->has_word row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n slot ->w2n slot+16<=dimword 64 ->remembered_pair row slot first second ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->remembered_pair st slot first second.
Proof.
intros C Ix Key Low Room (P & N) (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord key;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D0:has_word entry(strlit "dst")key) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z key i val C D0 W ltac:(pose proof(w2n_lt slot);lia) Run)as(width & Limit & _ & G & Mem).
split.
- change(memory z slot=Word first);rewrite Mem by(right;lia);exact P.
- change(memory z(slot+n2w 8)%w=Word second);rewrite Mem by(right;rewrite frame_slot_offset by lia;lia);exact N.
Qed.
Theorem index_row_keeps_pair input ctxt s0 k hdr lower row t h arr n i key slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start trie_row row ->table_and_tree row hdr h ->indexed_root_fields row h ->
has_word row(strlit "slice_arr")arr ->has_word row(strlit "n")(n2w n) ->has_word row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->indexed_descriptor_values row arr h n ->
FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->
w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->remembered_pair row slot first second ->
evaluate(trie_row,row)=(None,t) ->lower<=clock t ->remembered_pair t slot first second.
Proof.
intros D start Seen (Graph & Tr & Hr) Fields Ar Count Ix LT Bound Low Room Values Key Safe Before Fits W Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
pose proof(block_table_at_row_setter input ctxt s0 k row st hdr (n2w i) D Seen Ix Tr Path)as T.
pose proof(indexed_setter_hash_order input ctxt s0 k row st (n2w i) D Seen Ix Path)as Order.
destruct(paths_at_set_call start row st h (n2w i) M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path (path_code _ _(proj1 M)_ _ Seen) Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:has_word st(strlit "slice_arr")arr)by(unfold has_word;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:has_word st(strlit "i")(n2w i))by(unfold has_word;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key (n2w i)n (path_code _ _(proj1 M)_ _ Seen) Ix Key Safe Room Values
(join_indexed_root_fields row h Graph Fields) Path)as(Fst & Vst & Gl).
destruct(after_startup_index_hash_order start row trie_row M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Wst:remembered_pair st slot first second)by(apply(index_encoder_keeps_pair row st key (n2w i) slot first second (path_code _ _(proj1 M)_ _ Seen) Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(indexed_setter_value st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
pose proof(tracked_positive_descriptor_setter (pair_check:=exact_pair first second) start lower M Base)as Effect.
destruct(Effect (set_locals ls(dec_clock st)) mid h hdr slot 1 ptr len v Visit Hin (join_indexed_root_fields st h Owned Fst) Ptr Len Good
(proj1(remember_as_descriptor st slot h first second)Wst) ltac:(lia) Low Ord Order T Call Time)as(_ & After).
exact(proj2(remember_as_descriptor mid slot h first second)After).
Qed.
End Qa2X.

Module Qb8z.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP Qat QaQC Qfx QaK6 QaI.
Import QaPA QaUo.
Import Qkd Qci QaiA QUk Qcz Qau Qj6.
Import QaTv QaUp.
Import QaVj Qacn QPX QaXD QaWf QaWg Qa1w.
Import Qai QAw Qao Qa0j QaWi QaOM QHf QafN Qae9 Qad Qma QcX.
Import Qbfa QfD Qbg3 QfK Qfq QfE Qfh QeK Qc9 QdW.
Import QbuE.
Import QfN QbOJ QaY.
Import Qct8 QafA.
Definition after_request_encoding:=match after_withdrawal_trie with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem request_encoding_prefix {F}(s t:state 64 F) (hdr:word 64) ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->evaluate(after_withdrawal_trie,s)=(Some(panSem.Return ret),t) ->
exists base top n u last,reached after_withdrawal_trie s after_request_encoding u /\
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5 /\
FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\
heap_ptr_at u top /\w2n hdr<=w2n base /\w2n base+80<=w2n top<=w2n heap_limit /\request_prefix u base n(w2n top) /\
(forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Proof.
intros M (base & Hp & Low & Limit) E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(framed_request_array en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros a B;apply Older;lia.
Qed.
End Qb8z.

Module Qb01.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.

Import Parameters.
Import QcLf QcLg QaB5 Qbl4 Qadp QbuD QaWf QbU QFt QaW ProtectedGlobal Qa0j QayT Qazr Qab Qax QcN Qdy Qai QaXD QJ.
Import QbKg QaTv QsH.
Definition encoding_prefix_frame {F}(s t:state 64 F) (hdr:word 64):=
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Theorem indexed_fill_prefix_frame {F}(s t:state 64 F)h hp hdr live kinds node ret:
mapped s ->guest_arenas s ->split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->
has_word s(strlit "node")node ->w2n hdr<=w2n h ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Lay Run.
destruct(indexed_walk_start s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)
as(fr & head & post & next & At & Loop & Stack & Frames & Grow & PH & DH & AH & Older & Exit).
pose proof(returning_indexed_encoding_loop head post h next hdr fr [fr] live kinds
(path_mapped _ _ _ _ M At) AH Stack PH DH Frames Low (reached_fill_sponge s head _ (proj1 M) At Lay) Loop)as Keep.
intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_ & _ & _ & _ & _ & _ & Room & _);lia.
Qed.
Theorem node_rlp_prefix_frame {F}root(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start(function_body guestFn_node_rlp)s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low (Runtime & Arena) At Pool Typed In Nd E.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
pose proof Pool as(_ & _ & _ & Hp & _);destruct(Runtime s hp At Hp)as(Cap & Lay).
destruct Arms as[(Mem & Gl & Dom)|(en & z & rv & Ent & N & Same & Miss & Run & Mem & Gl & Dom)].
- intros a _ _;rewrite Mem;reflexivity.
- assert(K:encoding_prefix_frame en z hdr).
{ apply(indexed_fill_prefix_frame en z h hp hdr live kinds node rv (path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
intros a A B;rewrite Mem,K by assumption;rewrite Same;reflexivity.
Qed.
End Qb01.

Module Qb8A.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import list.
Import Qct6 QcN Qad QaT Qau.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].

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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import QcN QbU QadT QaL ProtectedGlobal QaW QJI Qau.
Definition header_keccak_args:list(exp 64):=[header_load(strlit "pl")64;header_load(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).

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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafA QaeS QagU Qs8 Qtp Qap QY Qci Qgu Qa1 QaZ Qae.
Import QaiG Q5J QcR QaM.
Import Qbx2 QbU QcN Qad.
Import Qb01 Qch8 Qb0P.
Theorem header_request_hash_prefix {F}(s t:state 64 F) base hp n dst hdr:
mapped s ->sha_globals s sha_state_address sha_pad_address ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->w2n sponge_frontier<=w2n hdr ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\encoding_prefix_frame s t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Active E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Before:w2n sponge_frontier<=w2n base)by lia.
Ltac param st := unfold st,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(request_hash_frame entry z base hp n dst hdr rv M SG H Cap ltac:(param entry) ltac:(param entry) ltac:(param entry)
Small Before Room ltac:(lia) Floor Fit Prefix Run)as(G & W).
split;[exact G|intros a A B;apply W;split;assumption].
Qed.
Theorem header_final_keccak_prefix {F}(s t:state 64 F) hdr dst ret:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
encoding_prefix_frame s t hdr.
Proof.
intros M (St & Pad & As & Ap & Rs & Rp) Dst Low Fit E.
destruct(returning_sequence (discard "keccak256" header_keccak_args) _ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(header_load(strlit "pl")72)=Some(ValWord n)).
{ destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(header_load(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(header_load(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(scalar_load_word s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
intros a Above Before;change(memory u a=memory s a);eapply(keccak_preserves_low_cell s u (header_load(strlit "pl")64)(header_load(strlit "pl")72)(loc "bh") _ _ dst n a (proj1 M) St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
Theorem header_hash_suffix_prefix {F}(s t:state 64 F) base hp n rh bh hdr ret:
mapped s ->sha_globals s sha_state_address sha_pad_address ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")rh ->has_word s(strlit "bh")bh ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->w2n sponge_frontier<=w2n hdr ->
evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->
encoding_prefix_frame s t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Active E.
destruct(returning_sequence (discard "compute_requests_hash" header_request_args) header_final_keccak _ _ _ eq_refl E)as(u & Hash & End).
destruct(header_request_hash_prefix s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Active Hash)as(G & Tu).
pose proof(discard_call_locals _ _ _ _ Hash)as L.
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite L;exact B).
assert(LayoutU:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier)by(unfold keccak_scratch_layout;rewrite G;exact Layout).
pose proof(header_final_keccak_prefix u t hdr bh ret (mapped_preserved _ _ _ _ Hash M) LayoutU Bu Blow Bfit End)as K.
intros a A Bound;rewrite(K a A Bound);apply Tu;assumption.
Qed.
End Qb8A.

Module QcLP.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QaWe QbQ.
Import Qbe9 Q7t QcN.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import QcR.
Import QbuC Qa76 QS9 QHf.
Import QaOM QbUB Qbg1 Qai.

Import Qfv Qav Qak Qad QaL QaWj QfA Qbx4 QbbI Qd5 QeB Qadp QaWi QaiE Qs4 QdQ.
Import Qa2X QbBD Qb0Q QbBE.
Theorem index_loop_keeps_pair input ctxt s0 k head t hdr mark lower arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start index_loop head ->table_and_tree head hdr mark ->indexed_root_fields head mark ->
has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->indexed_descriptor_values head arr mark n ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->(0<n ->descriptor_order start hdr arr) ->w2n hdr<=w2n mark ->
remembered_pair head slot first second ->w2n slot+16<=w2n mark ->descriptor_order start hdr slot ->
evaluate(index_loop,head)=(None,t) ->lower<=clock t ->remembered_pair t slot first second.
Proof.
intros D start Prior Saved Site Inv Typed0 Arr Count V Bound Room Order Low Initial SlotFit SlotOrder Loop End.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(internal_updates_closed start mark hdr lower M(declaration_base _ _ _ D)Low Prior Saved)as Writes.
pose proof(descriptor_rows_via_setter input ctxt s0 k hdr lower D (positive_descriptor_setter start lower M (declaration_base _ _ _ D)))as RowResult.
assert(All:forall fuel s,clock s=fuel ->reached index_loop head index_loop s ->table_and_tree s hdr mark ->
indexed_root_fields s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->indexed_descriptor_values s arr mark n ->
remembered_pair s slot first second ->evaluate(index_loop,s)=(None,t) ->remembered_pair t slot first second).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values Pair E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Pair].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(trie_row,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(byte_flow_sound trie_row eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:has_word s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult (dec_clock s) u mark arr n (w2n ix) Row Tree Typed A N Iw Lt Bound Low Room Values (descriptor_after_row_key input ctxt s0 k (dec_clock s) hdr arr D M (declaration_base _ _ _ D) Row (proj1(proj2 Tree)) (Order ltac:(lia))) B ltac:(lia))as(Tu & Vu).
destruct(descriptor_after_row_key input ctxt s0 k (dec_clock s) hdr arr D M (declaration_base _ _ _ D) Row (proj1(proj2 Tree)) (Order ltac:(lia)))as(key & K & Safe).
destruct(descriptor_after_row_key input ctxt s0 k (dec_clock s) hdr slot D M (declaration_base _ _ _ D) Row (proj1(proj2 Tree)) SlotOrder)as(key' & K' & Safe');rewrite K in K';injection K' as <-.
pose proof(index_row_keeps_pair input ctxt s0 k hdr lower (dec_clock s) u mark arr n (w2n ix) key slot first second D Row Tree Typed A N Iw Lt Bound Low Room Values K Safe Safe' SlotFit Pair B ltac:(lia))as PairU.
destruct Tree as(Graph & Tab & Hm);pose proof(timed_index_row_return input ctxt s0 k (dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia) u eq_refl (reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) TreeU Tu);try assumption.
+ unfold has_word;rewrite(framed_sound (strlit "slice_arr") trie_row eq_refl _ _ _ B Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "n") trie_row eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _) Inv Typed0 Arr Count V Initial Loop).
Qed.
End QcLP.

Module Qb8B.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK QpJ QZ QaN QvX QcJ.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QadT QaL ProtectedGlobal QaW Qa1 QaB1 QaC.
Definition publish_root_digest:=match node_hash_uncached with DecCall _ _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Opaque guestAst guest_table evaluate.
Import QbP Qad Qat QaQC Qfx QaK6 QaI.
Import QaPA QaUo QAw.
Import Qao Qkd Qci QaiA QUk Qcz Qau Qj6.
Import QaTv QaUp.

Import Qbx3 Qadp QbuD Qax QaWf.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Opaque guestAst guest_table evaluate.
Definition allocate_root_digest:=match node_hash_uncached with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Import Qb01 QbKg QaTv QsH.
Theorem publish_digest_prefix_frame {F}(s t:state 64 F)hdr node dst len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
encoding_prefix_frame s t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Node Dst Len Low Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E)as(u & Hash & Tail)end.
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Nu:has_word u(strlit "node")node)by(unfold has_word;rewrite Lu;exact Node).
assert(Du:has_word u(strlit "h")dst)by(unfold has_word;rewrite Lu;exact Dst).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & Store & Done).
destruct(stored_word u v _ (Var Local(strlit "h")) _ dst (increment_eval u _ _ _ Nu) Du Store)as(_ & W & Away).
destruct(store_keeps_bindings _ _ _ _ Store)as(Lv & Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(encoding_return v t _ _ _ Dv Done)as[-> ->].

intros a S H;change(memory v a=memory s a);rewrite Away by(intro Eq;subst a;lia).
exact(keccak_preserves_low_cell s u (RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h")) _ _ dst len a C St Pad Dst Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Fit Hash).
Qed.

Theorem allocate_digest_prefix_frame {F}(s t:state 64 F)hdr node hp ptr len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Hp Bound Node Pair Low Base E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z _ _ C A Alloc)as(p & Gp & Room & Limit & -> & Mem & Glob).
change(heap_ptr_at s p)in Gp;unfold heap_ptr_at in Gp,Hp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Bound);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Scratch:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord sponge_state_address));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord sponge_pad_address));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(publish_digest_prefix_frame en fin hdr node hp len ret (eq_trans Cz C) Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt heap_limit);lia) Tail)as K.
intros addr Lo Top;change(memory fin addr=memory s addr);rewrite (K addr Lo Top);change(memory z addr=memory s addr);rewrite Mem;reflexivity.
Qed.

Theorem uncached_digest_prefix_frame {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start node_hash_uncached s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->
sponge_block_table s hdr ->evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(node_rlp_prefix_frame root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
destruct(typed_node_rlp_table root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr & len & next & -> & Hp & Base & Cap & Scratch & Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite frame_slot_offset;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(allocate_digest_prefix_frame after last hdr node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite (K addr Lo Top);apply First;assumption.
Qed.
End Qb8B.

Module QcuB.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QHf QFt QsH.
Import QaWg Qbe8 Qcz Qj6 Qau QaVj Qao Qacn QPX.

Import QAw QbKg QaMn QaPA Qadp Qln QaUp.
Import Qb8B Qb01 QaNP.
Theorem node_hash_prefix_frame {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start(function_body guestFn_node_hash)s ->split_path_pool s h hp live kinds ->
indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(encoding_prefix_frame en last hdr);apply(uncached_digest_prefix_frame root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;intros a _ _;reflexivity.
Qed.
Definition digest_output_frame {F}(s t:state 64 F)(hdr dst:word 64):=
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->
(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Theorem nonempty_root_output_frame {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start nonempty_root_hash s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "root")node ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:encoding_prefix_frame en z hdr).
{ exact(node_hash_prefix_frame root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(returning_sequence copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(encoding_return u last (panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:has_word after(strlit "out")dst)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(path_code _ _(proj1 M)_ _ Site)as C.
pose proof(QdD.copy_call_range after u (Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.


Theorem index_root_output_frame {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start(function_body guestFn_mpt_root)s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At (hp & root & live & kinds & Pool & Data & Cell & Valid) H O Fit T E.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G & Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Stored & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:has_word en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(take_false _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(nonempty_root_output_frame origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit T Run).
Qed.


Theorem index_tail_output_frame {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start index_root_tail s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit T E.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ s t ret eq_refl E)as(after & Root & Rest).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(function_body guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists [ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(returned_discard_has_clock _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(index_root_output_frame origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit T Call)as Tmid.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ t ret eq_refl Rest)as(released & Release & End).
destruct(release_mark_effect (set_locals(locals s)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released t (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End QcuB.

Module Qcif.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP Qat QaQC Qfx QaK6 QaI.
Import QaPA QaUo.
Import Qkd Qci QaiA QUk Qcz Qau Qj6.
Import QaTv QaUp.
Import QaVj Qacn QPX QaWf QaWg Qa1w.
Import QAw Qao Qa0j QaWi QaOM QHf QafN Qae9 Qad Qma QcX.


Import QaWj QaNP QbKg Qdy QaXD Qai QfE.
Import Qa2X QcLP QcuB Qb01 QbbI QfA Qfv QbBD QbOP QfT QbBE.
Theorem indexed_builder_keeps_separate_pair input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
indexed_descriptor_call s initial arr n ->(0<n ->descriptor_order start hdr arr) ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n initial ->remembered_pair s slot first second ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->has_word s(strlit "out")dst ->
(w2n slot+16<=w2n dst \/w2n dst+32<=w2n slot) ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->remembered_pair t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair (mark & Hp & Low & Fit) Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(reached_indexed_empty_layout start u M B (reached_trans _ _ _ _ _ _ At Init))as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Tu:sponge_block_table u hdr).
{ apply(sponge_block_table_frame s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(index_loop,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(byte_flow_sound index_loop eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:table_and_tree head hdr mark).
{ split;[exact(empty_index_path_graph u mark Owned)|split;[exact Tu|unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(function_body guestFn_build_mpt_indexed)s index_loop head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(initialized_index_loop_closed input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph & Tpost & Handle).
assert(O:has_word head(strlit "out")dst)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:has_word head(strlit "mark")mark)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:has_word head(strlit "i")(n2w 0))by(injection Read as <-;unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key [<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(Hi & Arr0 & N0 & Bound & Size & V0).
unfold heap_ptr_at in Hi;rewrite Hp in Hi;injection Hi as <-.
assert(Call:indexed_descriptor_call s mark arr n)by(unfold indexed_descriptor_call;auto 8).
destruct(matched_descriptor_entry s head mark arr n Call Keys Old)as(Ah & Nh & Vh).
assert(Phead:remembered_pair head slot first second).
{ destruct Pair as(P1 & P2);split;rewrite Old;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia));lia. }
pose proof(index_loop_keeps_pair input ctxt s0 k head post hdr mark lower arr n slot first second D Prior Saved Head Inv
(empty_index_root_fields head mark Owned) Ah Nh Vh Bound Size Order Low Phead ltac:(lia) SlotOrder Loop Clk)as Ppost.
pose proof(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved s mark arr n At Call Order)as Fill.
assert(TabMark:sponge_block_table post mark)by(apply(sponge_block_table_frame post post hdr mark Tpost Low);auto).
assert(EndFrame:digest_output_frame post final mark dst).
{ apply(index_tail_output_frame index_root_tail post post final mark mark dst mark ret (path_mapped _ _ _ _ M Post) (N.le_refl _) (timed_typed_root_runtime start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (join_indexed_root_fields post mark Graph (Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk)) Handle);try assumption.
- unfold has_word;rewrite(framed_sound (strlit "out") index_loop eq_refl head post None Loop Logic.I);exact O.
- unfold has_word;rewrite(framed_sound (strlit "mark") index_loop eq_refl head post None Loop Logic.I);exact Mark. }
change(remembered_pair final slot first second);destruct Ppost as(P1 & P2);split;rewrite EndFrame;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia));lia.
Qed.
Theorem indexed_builder_keeps_pair input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
indexed_descriptor_call s initial arr n ->(0<n ->descriptor_order start hdr arr) ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair s slot first second ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->remembered_pair t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair Alloc Tab Out Dest Fit E Time.
destruct Alloc as(mark & Hp & Low & Cap).
destruct Call as(Initial & Rest);unfold heap_ptr_at in Initial,Hp;rewrite Hp in Initial;injection Initial as <-.
eapply(indexed_builder_keeps_separate_pair input ctxt s0 k s t hdr dst lower ret mark arr n slot first second D At Prior Saved);
try eassumption;try lia.
- exact(conj Hp Rest).
- exists mark;auto.
Qed.
End Qcif.

Module QcuC.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP Qat QaQC Qfx QaK6 QaI.
Import QaPA QaUo.
Import Qkd Qci QaiA QUk Qcz Qau Qj6.
Import QaTv QaUp.
Import QaVj Qacn QPX QaXD QaWf QaWg Qa1w.
Import Qai QAw Qao Qa0j QaWi QaOM QHf QafN Qae9 Qad Qma QcX.
Import Qbe8 Qbfa QfD Qbg3 QfK Qfq QfE Qfh QeK Qc9 QdW.
Import QaY.
Import Qfv Qbx4 QbbI QfA Qd5.
Import Qcif Qa2X QbOP.
Theorem transaction_trie_keeps_pair input ctxt s0 k pre last hdr dst wd arr (n:N) mark ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
allocated_through(w2n hdr)(globals pre) ->sponge_block_table pre hdr ->
has_word pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n heap_limit ->has_word pre(strlit "wr")wd ->
heap_ptr_at pre mark ->eval pre(header_load(strlit "pl")32)=Some(ValWord arr) ->eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->descriptor_order start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values pre arr mark n ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair pre slot first second ->lower<=clock last ->exists b,reached indexed_transactions pre after_header_trie b /\
evaluate(after_header_trie,b)=(Some(panSem.Return ret),last) /\has_word b(strlit "wr")wd /\allocated_through(w2n hdr)(globals b) /\locals b=locals pre /\sponge_block_table b hdr /\remembered_pair b slot first second.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
rewrite index_transactions_call in Run.
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args) after_header_trie pre last ret eq_refl Run)as(b & Call & Tail).
assert(Next:reached indexed_transactions pre after_header_trie b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:has_word b(strlit "wr")wd)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(indexed_call_heap_floor pre b header_trie_args (w2n hdr) C Floor Call)|]]]].
split;[exact(discard_call_locals _ _ _ _ Call)|].
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached QG.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:indexed_descriptor_call entry mark arr n).
{ split;[exact Hp|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(typed_returning_indexed_builder_table input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved (validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order) Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(indexed_builder_keeps_pair input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QcuC.

Module QcLQ.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP QaQC Qfx QaK6 QaI.
Import QaPA QaUo.
Import Qkd QaiA QUk Qcz Qau Qj6.
Import QaTv QaUp.
Import QaVj Qacn QPX QaXD QaWf QaWg Qa1w.
Import Qai QAw Qao Qa0j QaWi QaOM QHf QafN Qae9 Qad Qma QcX.
Import Qbe8 Qbfa QfD Qbg3 QfK Qfq QfE Qfh QeK Qc9 QdW.
Import Qae Qat.
Import Qci QbOI.
Import QaK8 Qb0M.
Import QfN QbKf QbuE QaY.
Import Qfv QbbI QfA Qb8p.
Import Qa2X Qcif.
Theorem withdrawals_trie_keeps_pair input ctxt s0 k s t hdr wd (n:N) ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_header_trie s ->allocated_through(w2n hdr)(globals s) ->
has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->sponge_block_table s hdr ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair s slot first second ->evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached after_header_trie s after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\remembered_pair u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved SlotOrder Front FitSlot Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(header_withdrawal_descriptor_frame s t hdr wd n ret (path_mapped _ _ _ _ M At) Floor W Count CountBound E)
as(base & top & b & last & Hit & Phase & Arr & Nn & Wb & Hp & Before & Range & Limit & Prefix & Old & Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")args) after_withdrawal_trie b last ret eq_refl Phase)as(u & Call & Tail).
assert(Next:reached after_header_trie s after_withdrawal_trie u) by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(reached_exit_clock _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:allocated_through(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(indexed_call_heap_floor b u args (w2n hdr)(proj1 Mb) Credit Call)|]]].
specialize(Table Tab).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached QG.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")wd)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:indexed_descriptor_call entry top base n).
{ split;[exact Hp|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(withdrawal_descriptor_values b base top n Prefix);[destruct Tab as(bs & tab & _ & _ & L & Lo & Hi & _);lia|exact Limit]. }
assert(Pb:remembered_pair b slot first second).
{ destruct Pair as(P1 & P2);split;rewrite Old;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia));lia. }
eapply(indexed_builder_keeps_pair input ctxt s0 k entry mid hdr wd lower rv top base n slot first second D Enter Prior Saved Fields (fun _=>or_introl Before) SlotOrder Front FitSlot Pb Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QcLQ.

Module QcLR.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP QaQC Qfx QaK6 QaI.
Import QaPA QaUo.
Import Qkd QaiA QUk Qcz Qau Qj6.
Import QaTv QaUp.
Import QaVj Qacn QPX QaXD QaWf QaWg Qa1w.
Import Qai QAw Qao Qa0j QaWi QaOM QHf QafN Qae9 Qad Qma QcX.
Import Qbe8 Qbfa QfD Qbg3 QfK Qfq QfE Qfh QeK Qc9 QdW.
Import Qae Qat.
Import Qci QbOI.
Import QaK8 Qb0M.
Import QfN QbKf QbuE QaY.
Import Qfv QbbI QfA Qb8p.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,
reached QG.entry_call start(function_body guestFn_build_mpt_indexed)entry ->indexed_descriptor_call entry mark arr n ->(0<n ->descriptor_order start hdr arr) ->matched_builder_result entry hdr lower.
Import QcLt QbKf QfT.
Import QcLQ Qa2X Qfv.
Theorem returning_withdrawals_pair input ctxt s0 k s t hdr wd ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_header_trie s ->allocated_through(w2n hdr)(globals s) ->
has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->sponge_block_table s hdr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair s slot first second ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached after_header_trie s after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\remembered_pair u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved SlotOrder Front Size Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(header_withdrawal_builder_state s t hdr wd ret Ms Floor W E)as(base & top & count & b & last & Hit & Phase & Read & Arr & Nn & Wb & Hp & Range & Limit & _).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")args) after_withdrawal_trie b last ret eq_refl Phase)as(u & Call & Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Args:has_word entry(strlit "slice_arr")base /\has_word entry(strlit "n")count).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(returning_indexed_builder_count entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(withdrawals_trie_keeps_pair input ctxt s0 k s t hdr wd (w2n count) ret lower slot first second D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End QcLR.

Module Qcig.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import QcuC Qa2X QaL QY QU QaWm QcLQ QcLR.
Theorem returning_header_trie_pairs input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->remembered_pair en slot first second ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->
descriptor_order start hdr slot ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists pre b last,reached payload_header_body en indexed_transactions pre /\reached indexed_transactions pre after_withdrawal_trie b /\evaluate(after_withdrawal_trie,b)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals b) /\remembered_pair b slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V (Row0 & Num0) SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(payload_header_scratch_layout start en M(declaration_base _ _ _ D)Site)as Layout.
destruct(payload_copy_older_words en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p & z & At & Tail & Key & Row & Mem1).
pose proof(header_copy_heap_floor en p (w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(older_words_at_indexed_transactions p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T & Mem2).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To;pose proof(reached_trans _ _ _ _ _ _ Site To)as Here.
destruct(transaction_digest_at_reached_call en fin pre hdr ret Me Hp Cap Run To)as(dst & Dest & Low & Fit).
destruct(withdrawal_digest_at_reached_transaction_trie en fin pre hdr ret Me Hp Cap Run To)as(wd & W & L & B).
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(header_trie_payload_slot en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
destruct(returning_trie_descriptor_loads pre last pl arr n ret Pl A N End)as(ReadA & ReadN).
destruct Credit as(mark & HpM & Grow);assert(Vpre:indexed_descriptor_values pre arr mark n).
{ intros j J;destruct(V j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold tx_length_cell in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(indexed_values_raise hdr mark ptr len ltac:(lia) Range)Nz))). }
pose proof(reached_return_time _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
assert(Pair:remembered_pair pre slot first second).
{ split;rewrite Keep;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia));lia. }
destruct(transaction_trie_keeps_pair input ctxt s0 k pre last hdr dst wd arr n mark ret lower slot first second D Here End ltac:(exists mark;auto) T Dest Low Fit W HpM ReadA ReadN (fun H=>proj2(Ord H)) Bound ltac:(lia) Vpre Prior Saved SlotOrder SlotLo SlotHi Pair ltac:(lia))
as(b & Path & Rest & Out & CreditB & Loc & Tab & PairB).
pose proof(reached_trans _ _ _ _ _ _ Here Path)as Hb.
destruct(returning_withdrawals_pair input ctxt s0 k b last hdr wd ret lower slot first second D Hb CreditB Out L ltac:(pose proof(w2n_lt heap_limit);lia) Tab Prior Saved SlotOrder SlotLo SlotHi PairB Rest ltac:(lia))
as(u & last' & More & Finish & Fl & Pu).
exists pre,u,last';split;[exact To|split;[exact(reached_trans _ _ _ _ _ _ Path More)|auto]].
Qed.
End Qcig.

Module Qboz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO QfD Qap Qfh.
Import QfZ.
Import Qf2 QfK.
Import Qfq Qai QJI QfV QbOJ QbuE Qbx2 QbOZ QbUJ Qb0U Qb8v QbO0 QeY Qem QaY QFt QaL.
Import Qfv Qd5 Qa2X Qb8z Qb8A QaWm Qkf Qcig.
Theorem returning_header_pair input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->remembered_pair en slot first second ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->
descriptor_order start hdr slot ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
remembered_pair fin slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(returning_header_trie_pairs input ctxt s0 k en fin hdr si pl arr n ret lower slot first second D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time)
as(pre & b & lastb & To & Hit & Phase & Fb & After).
pose proof(reached_trans _ _ _ _ _ _ To Hit)as PB.
pose proof(reached_trans _ _ _ _ _ _ Site PB)as Bs.
destruct(request_encoding_prefix b lastb hdr ret (path_mapped _ _ _ _ M Bs) Fb Phase)
as(base & hp & m & u & lastu & HitU & U & SmallN & Reqs & Hu & LowBase & Space & Prefix & _ & Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _ Hit HitU)as PU.
pose proof(header_hash_caller_slots pre u (path_mapped _ _ _ _ Me To) PU)as Slots.
destruct(late_digest_at_transaction_trie true en fin pre hdr ret Me Hp Cap Run To)as(rh & R & RL & RF).
destruct(late_digest_at_transaction_trie false en fin pre hdr ret Me Hp Cap Run To)as(bh & BH & BL & BF).
assert(Ru:has_word u(strlit "rh")rh)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact R).
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact BH).
pose proof(header_hash_suffix_prefix u lastu base hp m rh bh hdr ret (path_mapped _ _ _ _ M Us)
(request_hash_sha_globals start u M (declaration_base _ _ _ D) Us)(request_hash_keccak_layout start u M (declaration_base _ _ _ D) Us)
Hu (proj2 Space) Reqs Ru Bu SmallN LowBase (proj1 Space) RL ltac:(pose proof(w2n_lt heap_limit);lia) BL ltac:(pose proof(w2n_lt heap_limit);lia) Prefix ltac:(lia) U)as Out.
destruct header_hash_spine as(Closed & Spine & _).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed payload_header_body Spine en u after_request_encoding (proj1 Me) (reached_trans _ _ _ _ _ _ To PU) eq_refl)as Path.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold memory_globals in Data;injection Data as Mem G.
destruct After as(P & N);split;rewrite Mem,Out,Keep;try assumption;try(rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia));lia.
Qed.
End Qboz.

Module QaON.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaUr QaY1 QbuJ Qbb QaRw.
Import Qkf QcJ QaWm QbuN.
Import Qcc Qaz QeI Qa0 Qdz Qbu Qb7 Qek.
Definition header_scan_route:=[seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second].
Definition header_bind_mark (p:prog 64):=match p with DecCall key _ name _ _=>bool_decide(key=strlit "hdr" /\name=strlit "payload_header")|_=>false end.
Example header_scan_checked:
unique_route header_scan_route header_bind_mark initialized_attempt_tail header_binding /\
spine_check header_scan_route header_bind_mark header_bind_mark initialized_attempt_tail=true /\
Qag.read_only no_reads (before_mark header_bind_mark initialized_attempt_tail)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_header_block_tables input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start header_binding h ->
exists bs hp,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\heap_ptr_at h hp /\
w2n(block_key_address bs)+64<=w2n hp /\initial_block_tables h bs.
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct header_scan_checked as(U & Check & Read).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site)as(st & Origin & Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(initialized_attempt_block_tables input ctxt s0 k st D Origin)as(bs & hp & G & H & Bound & Layout).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Check (proj1 Ms) Route))as(t & Run & Mg).
pose proof(read_only_sound _ (@no_reads_sound _) _ Read _ _ _ (proj1 Ms) Run)as Same.
assert(Gl:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite <-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
exists bs,hp;split;[rewrite Gl;exact G|split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Bound|]]].
apply(initial_block_tables_frame st h bs Layout);[rewrite(proj2(path_mapped _ _ _ _ M Site));symmetry;exact(proj2 Ms)|intros;rewrite Mem;reflexivity].
Qed.
End QaON.

Module QcuD.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qkf Qcie Qboz QaWm Qa2X.
Import QaON QeI Qaz.
Theorem initialized_header_group_frame input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists h hdr ret fin si pl bs,digit_workspace_before start si /\reached QG.entry_call start header_binding h /\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin) in
reached QG.entry_call start constructor_tail out /\reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\
has_word out(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\
allocated_through(w2n hdr)(globals out) /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\sponge_block_table out hdr /\memory out si=Word pl /\allocated_withdrawal_slice(memory out)pl /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables out bs.
Proof.
intros D start Root Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_header_inputs input ctxt s0 k sys D Root)
as(h & hp & si & pl & key & bs & arr & n & Digit & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).

destruct(reached_header_block_tables input ctxt s0 k h D Site)as(bs' & hp' & B' & H' & KeyEnd & Layout).
rewrite Bs in B';injection B' as <-;unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h (function_body guestFn_process_unchecked_system_transaction) sys)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body (set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction) sys (proj1 Mh) (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run;exists h,hp,rv,last,si,pl,bs end.
assert(At:reached QG.entry_call start payload_header_body entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:has_word entry(strlit "si")si)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Tail) as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
change(clock sys<=clock fin)in Cl.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+16<=w2n hp ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:descriptor_order start hp a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as <-;lia).
exact(proj1(returning_header_pair input ctxt s0 k entry fin hp si pl arr n ret lower a first second D At H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V ltac:(split;[exact A|exact B]) ltac:(lia) Top OrdA Prior Saved Run ltac:(lia))). }
split;[exact Digit|];split;[exact Site|split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]]].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[lia|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]].
split;[exact(returning_payload_header_floor entry fin (w2n hp) ret (proj1 Mh) ltac:(exists hp;split;[exact H|lia]) Run)|].
split;[change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,entry)(proj1 Mh) eq_refl _ _ Run);exact Bs|].
split;[exact(returning_validated_header_table input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia) ltac:(lia) Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|].
split;[change(memory fin si=Word pl);rewrite Keep by lia;exact Obj|].
split;[apply(withdrawal_slice_transfer (memory h)(memory fin)pl Slice);intros off [->| ->];apply Keep;rewrite frame_slot_offset;pose proof(w2n_lt hp);lia|].
split;[exact KeyEnd|]. apply(initial_block_tables_frame h _ bs Layout).
+ exact(proj1(evaluate_invariants _ _ _ _ Run)).
+ intros a Lo Top;apply Keep;lia.
Qed.
End QcuD.

Module QbBL.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qax Qgn Qgl Qgm Qfs QaA Qek.
Import QcuD Qkf QaWm.
Definition withdrawal_objects {F}(s:state 64 F)(si pl:word 64) :=
memory s si=Word pl /\allocated_withdrawal_slice(memory s)pl.
Lemma withdrawal_objects_frame {F}(s t:state 64 F) si pl (hi:word 64):
withdrawal_objects s si pl ->w2n si+96<=w2n pl ->w2n pl+64<=w2n hi ->
(forall a,w2n si<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->withdrawal_objects t si pl.
Proof.
intros (Obj & Slice) Gap End Keep;split;[rewrite Keep by lia;exact Obj|].
apply(withdrawal_slice_transfer (memory s)(memory t)pl Slice);intros off [->| ->];apply Keep;rewrite frame_slot_offset;pose proof(w2n_lt hi);lia.
Qed.
Import QeI Qaz.
Theorem initialized_validation_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists s hdr si pl bs,reached QG.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr /\has_word s(strlit "si")si /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\digit_workspace_before start si /\
w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\withdrawal_objects s si pl /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables s bs.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_header_group_frame input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(h & hdr & ret & fin & si & pl & bs & Digit & Bind & At & End & Si & Front & Gap & PlHi & BsHi & Floor & Bs & Tab & Obj & Slice & KeyEnd & Group).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) constructor_tail out _ sys (proj1(path_mapped _ _ _ _ M At)) eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip block_hash_allocation)out (function_body guestFn_process_unchecked_system_transaction)sys)in End.
destruct(system_scan_sequence panLang.Skip block_hash_allocation out sys eq_refl eq_refl (proj1(path_mapped _ _ _ _ M At)) End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(system_versioned_table_frame start out sys hdr lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit) Next Floor Tab Prior Saved Cut)
as(v & Visit & Rest & Av & Fv & Sv & Kv & Tv).
destruct(system_validation_table_frame start v sys hdr M Visit Rest Av Fv Tv)
as(last & Reach & Tail & Al & Fl & Sl & Kl & Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite <-(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) validation_site last _ sys (proj1(path_mapped _ _ _ _ M Reach)) eq_refl Tail));exact Bsys. }
exists last,hdr,si,pl,bs;split;[exact Reach|split;[exact Tail|split;[exact Al|split;[exact Fl|split;[exact Tl|]]]]].
split;[unfold has_word;rewrite Sl,Sv;exact Si|split;[exact Bend|split;[exact Digit|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]]].
split.
- apply(withdrawal_objects_frame out last si pl hdr (conj Obj Slice) Gap ltac:(lia));intros a A Top;rewrite Kl,Kv;try reflexivity;lia.
- split;[exact KeyEnd|];apply(initial_block_tables_frame out last bs Group).
+ rewrite(proj2(path_mapped _ _ _ _ M Reach));symmetry;exact(proj2(path_mapped _ _ _ _ M At)).
+ intros a Lo Top;rewrite Kl,Kv;try reflexivity;lia.
Qed.
End QbBL.

Module QbuO.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt QbV Qax Qp1 Qbc QG Qa1 Qlm Qao.
Import QcJ QxL Qap QbU.
Import QgV QtF Qjl Qne.
Import QbBx.
Import QbOM Qad1.
Import Qb8r QhN QcT QamI.
Import Qbb.
Import QfP QeK.
Example validation_before_workspace_exclusion:
List.forallb(excluded_entry (before_call "validate_header") after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_validation_workspace {F} a b(s u:state 64 F)p:code s=guest_table ->
before_call "validate_header" (Seq a b)=false ->excludes_site (before_call "validate_header") after_init_name a=true ->
before_call "validate_header" p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off Ex K Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ validation_before_workspace_exclusion _ _ _ _ C Ex Rest);congruence|eauto].
Qed.
Theorem reached_validator_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
before_call "validate_header" p=true ->reached QG.entry_call start p u ->
exists ws,heap_ptr_at(startup_mpt_state start)ws /\FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_validation_workspace first_initializer _ entry u p (proj1 M0) eq_refl eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_validation_workspace sha_start _ a u p (proj1 Ma) eq_refl eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_validation_workspace sponge_start _ b u p (proj1 Mb) eq_refl eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_validation_workspace mpt_ssz_start _ c u p (proj1 Mc) eq_refl eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_validation_workspace mpt_start _ d u p (proj1 Md) eq_refl eq_refl Mark T4) as(e & Mpt & T5).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
change(reached(Seq workspace_start after_workspace)e p u)in T5.
destruct(before_validation_workspace workspace_start _ e u p (proj1 Me) eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e))by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(before_workspace_arenas _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws (proj1 Me) H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- exact(Stable p u T6).
Qed.
End QbuO.

Module Qb02.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qax Qgn Qgl Qgm Qfs QaA Qek.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import QhN QbBL QbuO QbuM Qkf.
Import QeI Qaz.
Theorem initialized_environment_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists out hdr si pl bs,reached QG.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr /\has_word out(strlit "si")si /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\withdrawal_objects out si pl /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables out bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_validation_group input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Visit & Next & (hp & fp & sp & P & O) & (floor & Ptr & Low & High) & T & Si & B & Digit & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) eq_refl Visit)
as(ws & HpW & W).
specialize(Digit ws HpW).

pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
assert(Writes:header_digit_words en ws)by(exact(validator_division_frame start en ws M At W)).
destruct(returning_validation_words en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
destruct(returning_validation_table en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia) T Writes Body)as(_ & Tout).
exists (set_locals(locals s)mid),hdr,si,pl,bs;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact Floor|split;[exact Tout|]]]].
split;[exact Si|split].
+ change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(header_body,en)(proj1 Ms) eq_refl _ _ Body);exact B.
+ split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]].
split;[|split;[exact KeyEnd|]].
* apply(withdrawal_objects_frame s (set_locals(locals s)mid) si pl hdr Obj Gap ltac:(lia));intros a A Top;apply Keep;lia.
* apply(initial_block_tables_frame s _ bs Group);[exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a Lo Top;apply Keep;lia].
Qed.
End Qb02.

Module Qcih.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QdW QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qax Qah.
Import QdS QkT Qhn.
Import Qci QbBL Qb02 Qek.
Import QeI Qaz.
Theorem initialized_execute_suffix_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists t hdr si pl bs,reached QG.entry_call start execute_suffix t /\reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr /\has_word t(strlit "si")si /\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\withdrawal_objects t si pl /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_environment_group input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Site & Next & (floor & Ptr & Low & High) & Table & Si & Bs & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & SlotCheck);destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-(f_equal snd Mg:globals last=globals t);exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms) eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia).
exists t,hdr,si,pl,bs;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))]. }
split.
- apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[unfold has_word;rewrite SiT;exact Si|split;[rewrite Gbs;exact Bs|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]].
split;[|split;[exact KeyEnd|]].
+ apply(withdrawal_objects_frame s t si pl hdr Obj Gap ltac:(lia));intros;apply Keep;lia.
+ apply(initial_block_tables_frame s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
Qed.
End Qcih.

Module QdY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QY.
Open Scope N_scope.

Definition withdrawal_inputs {F}(s:state 64 F)pl rows n bs:=
has_word s(strlit "pl")pl /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl /\w2n pl+64<=w2n bs /\
sourceBase<=w2n rows /\w2n rows+44*w2n n<=w2n bs /\gas_cell s pl 48=panSem.Word rows /\gas_cell s pl 56=panSem.Word n.
End QdY.

Module Qcii.
Import QaY Qac Qba Qcy.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qcih QbBL Qci Qc9 QaB QaT QaWm QdY QbF QaRw QfM QaL QY.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F) si pl bs:
has_word entry(strlit "si")si ->withdrawal_objects entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->
w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached block_body entry(function_body guestFn_process_unchecked_system_transaction)sys ->
exists s rows n,reached block_body entry output_init s /\reached output_init s(function_body guestFn_process_unchecked_system_transaction)sys /\
state_frame s=state_frame entry /\withdrawal_inputs s pl rows n bs.
Proof.
intros Si (Obj & rows & n & Rslot & Nslot & Rlow & End) Bs Gap Size Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v |- _=>
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W);
unfold has_word in X;rewrite Si in X;injection X as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply bind_other;[discriminate|apply bind_same]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import QeI Qaz.
Theorem initialized_output_block_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists s hdr pl rows n bs,reached QG.entry_call start output_init s /\reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr /\w2n bs<=w2n hdr /\withdrawal_inputs s pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables s bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_execute_suffix_group input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Visit & Next & Floor & T & Si & Bs & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with has_word ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in * end.
assert(SiE:has_word entry(strlit "si")si)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start block_body entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out & rows & n & R & Rsys & Eq & W).
exists out,hdr,pl,rows,n,bs;split;[exact(reached_trans _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(initial_block_tables(state_frame out)bs);rewrite Eq;exact Group]]]]]]].
+ change(allocated_through(w2n hdr)(globals(state_frame out)));rewrite Eq;exact Floor.
+ change(sponge_block_table (state_frame out) hdr);rewrite Eq;exact T.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qcii.

Module Qgw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qfs Qa0 Q1F.
Import QbF QfP.
Import Qf9 QdY QacN QaG Qfz Qba QaI QcD.
Lemma old_input_frame {F}(s t:state 64 F)pl rows n bs:
withdrawal_inputs s pl rows n bs ->
FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n bs -> memory t a=memory s a) ->withdrawal_inputs t pl rows n bs.
Proof.
intros (P & B & Lo & Hi & R & N & X & Y) L G W;split;[unfold has_word;rewrite L;exact P|split;[rewrite G;exact B|]].
split;[exact Lo|split;[exact Hi|split;[exact R|split;[exact N|]]]].
unfold gas_cell in *;rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt bs);lia);exact(conj X Y).
Qed.
Definition header_prefix_frame {F}(s t:state 64 F)(hdr:word 64):=
FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall a,w2n a+8<=w2n hdr ->memory t a=memory s a.
Lemma header_prefix_trans {F}(s u t:state 64 F)hdr:
header_prefix_frame s u hdr ->header_prefix_frame u t hdr ->header_prefix_frame s t hdr.
Proof. intros (P & B & M)(Q & C & N);split;[congruence|split;[congruence|intros;rewrite N,M by assumption;reflexivity]]. Qed.
Definition output_prefix_route(p:prog 64):=forall F(s sys:state 64 F) hdr bo,
mapped s ->block_output_layout s hdr bo ->reached p s sysbody sys ->
exists t,reached p s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\block_output_layout t hdr bo /\header_prefix_frame s t hdr.
Lemma prefix_route_stop:output_prefix_route bal_initialization_site.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|split;[exact R|split;[exact L|repeat split;reflexivity]]]. Qed.
Lemma prefix_route_store off value q:off<88 ->output_prefix_route q ->output_prefix_route(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) (Store(gas_addr(strlit "bo")off)value) _ _ _ (proj1 M) eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,?st) |- _=>pose proof E as Run;pose proof(output_store_layout _ _ _ _ _ _ M Layout Small E)as Kept;pose proof(mapped_preserved _ _ _ _ E M)as Map;set(after:=st)in * end.
assert(Wt:header_prefix_frame s after hdr).
{ destruct Layout as(Bo & Low & (hp & H & End & Cap) & Tab);destruct(store_keeps_bindings _ _ _ _ Run)as(L & G).
split;[rewrite L;reflexivity|split;[rewrite G;reflexivity|]].
intros a Size;apply(store_above s after (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|exact Run|lia]. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t & At & Reach & LayoutT & Last).
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(header_prefix_trans _ _ _ _ Wt Last)))].
Qed.
Lemma prefix_route_factory k key sh args q:outside_system(block_factory_name k)=true ->key<>strlit "pl" ->output_prefix_route q ->
output_prefix_route(DecCall key sh (block_factory_name k)args q).
Proof.
intros Allowed Different Next F s sys hdr bo M Layout R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) E Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(factory_output_layout k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(mapped_preserved _ _ _ _ E M)as Map;pose proof(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) C E)as G;
destruct(block_factory_frame k _ _ _ _ _ _ _ (w2n bo+88)(prior_words (w2n bo+88)(memory s)) M C (proj1(proj2(proj2 Layout))) ltac:(auto) ltac:(intros a A;reflexivity) E)as(_ & Mem) end.
lazymatch type of Tail with reached _ ?entry _ _=>set(after:=entry)in * end.
assert(Wt:header_prefix_frame s after hdr).
{ split;[unfold after,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[apply G;auto|]].
intros a Size;apply Mem;pose proof(proj1(proj2 Layout));lia. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t & At & Reach & LayoutT & Last).
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(header_prefix_trans _ _ _ _ Wt Last)))].
Qed.
Theorem prefix_crosses_factories:output_prefix_route output_tail.
Proof. repeat first[apply prefix_route_stop|apply prefix_route_store;[vm_compute;reflexivity|]|apply(prefix_route_factory BlockAllocate);[reflexivity|discriminate|]|apply(prefix_route_factory BlockList);[reflexivity|discriminate|]]. Qed.
End Qgw.

Module Qa6I.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QdZ Qap Qdd.
Import QcN.
Import QbF Qal4 QJj QchQ Qax QbU.
Import QdY QZ Qac Qci.
Import Qgw.
Lemma initialized_output_prefix_frame {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
evaluate(allocate_output,s)=(None,a) ->evaluate(clear_output,a)=(None,t) ->header_prefix_frame s t hdr.
Proof.
intros M P O Low Alloc Clear.
destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B & Pa & Oa & Room).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Ma.
destruct(allocate_global_layout s a (strlit "bo") 88 hp (proj1 M)(proj1 P)(proj1(proj2 O)) ltac:(vm_compute;reflexivity) Alloc)as(_ & _ & _ & G).
pose proof(allocation_memory s a(strlit "bo")88 (proj1 M) Alloc)as Mem.
assert(La:locals a=locals s)by exact(global_call_locals _ _ _ _ _ Alloc).
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & rt & rv & mid & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity) eq_refl (proj1 Ma) L (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next hp(n2w 88)));lia) Body)as(Globals & Words).
split;[cbn[set_locals locals];rewrite La;reflexivity|].
split;[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity|].
intros addr Size;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
Lemma output_initialize_withdrawals {F}(s a t:state 64 F)pl rows n bs hp fp sp:
mapped s -> arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n bs<=w2n hp ->
withdrawal_inputs s pl rows n bs ->
evaluate(allocate_output,s)=(None,a) -> evaluate(clear_output,a)=(None,t) ->
withdrawal_inputs t pl rows n bs.
Proof.
intros M P O Low W Alloc Clear;destruct(initialized_output_prefix_frame s a t bs hp fp sp M P O Low Alloc Clear)as(Pl & Bs & Keep).
exact(old_input_frame s t pl rows n bs W Pl Bs Keep).
Qed.
End Qa6I.

Module QgI.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import QbO3 QbBK QbF Qgj QFi Qdy Qai QsZ Qiy QlA Qih.
Import Qcii Qa6I QdY.
Import QJj Qdj Qawd QuZ QZ Qae Qal4 QaD.
Import alignment.
Import Qgv.


Import QeI Qaz.
Theorem initialized_cleared_block_group input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists t hdr bo hp fp sp pl rows n bs,reached QG.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\w2n bs<=w2n hdr /\withdrawal_inputs t pl rows n bs /\leaf_table_slot t bo 64(n2w 0) /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_output_block_group input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & pl & rows & n & bs & At & R2 & Floor & T & Below & W & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab);
pose proof(output_initialize_withdrawals _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia) W A B)as Wt;destruct(initialized_output_prefix_frame _ _ _ hdr bo fp sp Ms P O Low A B)as(_ & _ & Keep) end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(heap_next bo(n2w 88)));lia).
assert(Z:gas_cell t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(allocate_output,s)=(None,?allocated),Clear:evaluate(clear_output,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(output_request_count_zero allocated t bo (proj1(mapped_preserved _ _ _ _ A Ms)) G Al Range Clear)end. }
assert(Word:leaf_table_slot t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;lia).
apply heap_word_access;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:initial_block_tables t bs).
{ apply(initial_block_tables_frame s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End QgI.

Module QeQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import QaA QdW Qa0 Q1F.
Import QiS Qa3 Qfz Qf9 Qd3 Qgj Qb4 QfJ Qax QaDb Qfs Qdy Qai QsZ Qiy QlA Qih.
Import Qb1 Qgw QdY.
Import alignment.
Definition installed_builder_regions {F}(s:state 64 F)(floor:N):=
exists lo buf stop, floor<=w2n lo /\heap_ptr_at s stop /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables s lo buf builder_rows.
Lemma returning_builder_regions {F}(s t:state 64 F)floor:
mapped s ->guest_arenas s ->allocated_through floor(globals s) ->evaluate(bal_call,s)=(None,t) ->
installed_builder_regions t floor /\exists lo,floor<=w2n lo /\header_prefix_frame s t lo.
Proof.
intros M (hp & fp & sp & P & O) (old & Ptr & End & Hi) Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(builder_initialization en mid hp rv M (proj1 P)(proj1 O) Hi (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)as(buf & stop & Stop & Al & Lo & BufAl & Space & Buf & Tables & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,en) (proj1 M) _ _ _ Body);vm_compute;reflexivity. }
split.
- exists hp,buf,stop;exact(conj End(conj Stop(conj BufAl(conj Space(conj Buf Tables))))).
- exists hp;split;[exact End|split;[reflexivity|split;[apply Keys;auto|exact Mem]]].
Qed.
End QeQ.

Module Qa36.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QwC Qa1 Q4P QcP Qha Qau Qcp Qkc QdD.
Definition append_copy source length:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];source;length].
Theorem appended_copy_range {F}(s t:state 64 F) blob len source length:
mapped s ->has_word s(strlit "blob")blob ->eval s length=Some(ValWord len) ->w2n blob<=scratchStart ->
evaluate((append_copy source length),s)=(None,t) ->
w2n len<=heapEnd+31 /\locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1) by(apply frame_slot_offset;change scratchStart with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w)) by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ copy_globals_env (append_copy source length) eq_refl s t _ (proj1 M) Run)).
assert(L:locals t=locals s)by(exact(discard_call_locals _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];source;length]=Some vs) in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(source))as[v|] in Args;[injection Args as <-|discriminate].
rewrite(proj1 M)in Look;destruct(lookup_copy_parameters _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(memcpy_unsigned_limit en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite <-Pos;apply(QdD.copy_call_range s t (Op asm.Add[loc "blob";Const(n2w 1)]) (source) length (blob+n2w 1)%w (w2n len) (proj1 M) A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31) with 33806089735 in Bound;change(dimword 64) with 18446744073709551616;lia.
Qed.
End Qa36.

Module QaNa.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import QDd Qa0i QaYY Qae Qad QaB QaZ.
Import Qau Qa36 QazN QaA QZ QJ Qpt Q6L QRR QHm QU.
Local Abbreviation append_body:=(function_body guestFn_requests_append).
Definition append_size:exp 64:=Op asm.Add[loc "n";Const(n2w 8)].
Definition append_publish:=match append_body with DecCall _ _ _ _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Definition append_payload:=Seq(StoreByte(loc "blob")(loc "type_byte"))(Seq(append_copy(loc "data")(loc "n"))append_publish).
Lemma put_byte_never_returns {F}(s t:state 64 F)dst src rv:evaluate(StoreByte dst src,s)<>(Some(panSem.Return rv),t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s dst)as[[[a]| |]|],(eval s src)as[[[w]| |]|];try discriminate;destruct(mem_store_byte _ _ _ _ _);discriminate. Qed.
Theorem appended_payload_frame {F}(s t:state 64 F) hp len ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")len ->
evaluate(append_body,s)=(Some(panSem.Return ret),t) ->
exists (pub fin:state 64 F)(next:word 64), evaluate(append_publish,pub)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\globals t=globals fin /\globals pub=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs pub=memaddrs s /\be pub=be s /\
has_word pub(strlit "blob")hp /\has_word pub(strlit "n")len /\
w2n hp+w2n len+8<=w2n next /\w2n next<=w2n heap_limit /\
forall a,w2n a+8<=w2n hp ->memory pub a=memory s a.
Proof.
intros M H Hi Len Run;set(size:=(len+n2w 8)%w).
assert(V:eval s append_size=Some(ValWord(n2w(w2n size))))by(rewrite n2w_w2n;exact(increment_eval s _ _ (n2w 8) Len)).
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[append_size]append_payload,s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Payload & ->).
cbn[extra.OPT_MMAP]in Args;rewrite V,n2w_w2n in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z size val (proj1 M) eq_refl Call)as(p & Ptr & Bound & Limit & -> & Mem & Gb) end.
change(heap_ptr_at s p)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bound Hi)as Room.
set(b:=set_var(strlit "blob")(ValWord hp)(set_locals(locals s)z))in *.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(Lb:locals b=locals s |+(strlit "blob",ValWord hp))by reflexivity.
assert(Bb:be b=be s)by(exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Call))))).
change(memory b=memory s)in Mem.
change(globals b=globals s |+(strlit "heap_ptr",ValWord(heap_next hp size)))in Gb.
destruct(seq_return_after (StoreByte(loc "blob")(loc "type_byte")) _ _ _ _ (fun a b w=>put_byte_never_returns a b _ _ w) Payload)as(u & Tag & More).
destruct(returning_sequence (append_copy(loc "data")(loc "n")) _ _ _ _ eq_refl More)as(pub & Copy & End).
assert(Blob:has_word b(strlit "blob")hp)by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (loc "blob")(loc "type_byte") b u hp (w2n hp) 1 Blob ltac:(lia) Tag)as(Lu & Gu & TagFrame).
assert(Bu:has_word u(strlit "blob")hp)by(unfold has_word;rewrite Lu;exact Blob).
assert(Nu:has_word u(strlit "n")len)by(unfold has_word;rewrite Lu,Lb,FLOOKUP_UPDATE;exact Len).
destruct(appended_copy_range u pub hp len (loc "data")(loc "n")(mapped_preserved _ _ _ _ Tag Mb) Bu Nu Hi Copy)as(Small & Lp & Gp & CopyFrame).
assert(Exact:w2n size=w2n len+8)by(unfold size;apply frame_slot_offset;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
exists pub,fin,(heap_next hp size);split;[exact End|split;[reflexivity|split;[reflexivity|split;[rewrite Gp,Gu;exact Gb|]]]].
assert(Dom:memaddrs pub=memaddrs s)by(exact(eq_trans(proj2(mapped_preserved _ _ _ _ Copy (mapped_preserved _ _ _ _ Tag Mb)))(eq_sym(proj2 M)))).
assert(Byte:be pub=be s)by(rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Tag))));exact Bb).
split;[exact Dom|split;[exact Byte|split;[unfold has_word;rewrite Lp;exact Bu|split;[unfold has_word;rewrite Lp;exact Nu|split;[lia|split;[exact Limit|]]]]]].
intros a Old;rewrite CopyFrame by(left;lia);rewrite TagFrame by(left;lia);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaNa.

Module QcLS.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb0B Qa0i QaI QaC QaZ.
Import QaT Qba QaNa QaD QaJ Qcr Qaj Qab Qac QaB QZ Qau QY.
Lemma output_field_read {F}(s:state 64 F)bo off w:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo off w ->
eval s(gas_load(strlit "bo")off)=Some(ValWord w).
Proof.
intros B(D & W);unfold gas_load;cbn[eval];rewrite(gas_address_eval _ _ _ _ B);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[_|Bad];[|contradiction];change(Some(Val(gas_cell s bo off))=Some(ValWord w));rewrite W;reflexivity.
Qed.
Definition append_index_address (extra:bool):exp 64:=Op asm.Add
([gas_load(strlit "bo")56;Panop Mul[loc "k";Const(n2w 16)]]++if extra then [Const(n2w 8)] else []).
Lemma append_index_eval {F}(s:state 64 F)bo base idx extra:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo 56 base ->has_word s(strlit "k")idx ->
let slot:=(base+idx*n2w 16)%w in
eval s(append_index_address extra)=Some(ValWord(if extra then (slot+n2w 8)%w else slot)).
Proof.
intros B Field Id;pose proof(output_field_read _ _ _ _ B Field)as LoadedValue;destruct extra;cbn[loc append_index_address List.app eval extra.OPT_MMAP];
rewrite LoadedValue,Id.
- change(Some(ValWord(base+(idx*n2w 16+n2w 8))%w)=Some(ValWord((base+idx*n2w 16)+n2w 8)%w));rewrite WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(base+(idx*n2w 16+n2w 0))%w)=Some(ValWord(base+idx*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem appended_descriptor_frame {F}(s t:state 64 F)bo base idx blob bytes rv:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot s bo 56 base ->leaf_table_slot s bo 64 idx ->has_word s(strlit "blob")blob ->has_word s(strlit "n")bytes ->
let slot:=(base+idx*n2w 16)%w in (bo+n2w 56)%w<>slot ->
evaluate(append_publish,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w /\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros B Array Count Blob Nn slot Apart Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & Writes & ->).
change(eval s(gas_load(strlit "bo")64)=Some v)in Read;rewrite(output_field_read _ _ _ _ B Count)in Read;injection Read as <-.
set(b:=set_var(strlit "k")(ValWord idx)s)in *.
assert(Id:has_word b(strlit "k")idx)by apply bind_same.
destruct(return_after_store _ _ _ _ _ _ Writes)as(u & S0 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(z & S8 & More).
destruct(return_after_store _ _ _ _ _ _ More)as(last & SN & End).
destruct(store_keeps_bindings _ _ _ _ S0)as(Lu & Gu);destruct(store_keeps_bindings _ _ _ _ S8)as(Lz & Gz);destruct(store_keeps_bindings _ _ _ _ SN)as(Lw & Gw).
assert(BlobB:has_word b(strlit "blob")blob)by(apply bind_other;[discriminate|exact Blob]).
destruct(stored_word _ _ _ (loc "blob") _ _ (append_index_eval b bo base idx false B Array Id) BlobB S0)as(_ & W0 & F0).
assert(Au:leaf_table_slot u bo 56 base).
{ destruct Array as(D & W);split;[rewrite(proj1(evaluate_invariants _ _ _ _ S0));exact D|unfold gas_cell;rewrite F0 by exact Apart;exact W]. }
assert(Nu:has_word u(strlit "n")bytes)by(unfold has_word;rewrite Lu;apply bind_other;[discriminate|exact Nn]).
destruct(stored_word _ _ _ _ _ _ (append_index_eval u bo base idx true ltac:(rewrite Gu;exact B) Au ltac:(unfold has_word;rewrite Lu;exact Id)) (increment_eval u _ _ (n2w 1) Nu) S8)as(_ & W8 & F8).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval z _ bo 64 ltac:(rewrite Gz,Gu;exact B)) (increment_eval z _ _ (n2w 1) ltac:(unfold has_word;rewrite Lz,Lu;exact Id)) SN)as(_ & Wn & Fn).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
split;[exact(eq_trans Gw(eq_trans Gz Gu))|split;[exact Wn|]].
intros a X Y Z;change(memory last a=memory s a);rewrite Fn by exact Z;rewrite F8 by exact Y;rewrite F0 by exact X;reflexivity.
Qed.
End QcLS.

Module QcLT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Import QRR QWz.
Import Q2W Qg5 Qi7.
Theorem owned_block_segments_frame {F}(s t:state 64 F)cap bs tab (owns:word 64->N->Prop):
owned_block_read_layout s cap bs tab owns ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n cap ->
(forall base bytes,owns base bytes ->segment_apart base bytes b n) ->
forall a,contained_word b n a ->memory t a=memory s a) ->
owned_block_read_layout t cap bs tab owns.
Proof.
intros(Bs & (D & S) & Floor & Gap & Fit & Outside & Rows) Gl Dom Byte Keep.
assert(BLo:88<=w2n bs)by(assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
split;[rewrite Gl;exact Bs|split;[split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite <-S;apply(Keep bs 80 BLo ltac:(lia) ltac:(lia) Outside);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt cap);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Rows as[Empty|(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)].
- left;pose proof Empty as(ks & ns & ord & half & _ & _ & _ & _ & _ & _ & _ & _ & Sep).
apply(empty_header_transport s t cap cap tab _ _ _ Empty (N.le_refl _) Dom);intros i I;unfold gas_cell;apply(Keep tab 88 ltac:(lia) ltac:(lia) Fit (fun base bytes Own=>proj1(Sep base bytes Own)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt cap);lia);lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Range) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
pose proof Ready as((Lay & _) & _);pose proof Lay as((NF & NE & _) & KF & KE & _).
intros b n a Member Cell;apply(Keep b n);try exact Cell.
+ destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+ destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+ exact(table_segments_fit s tab ks ns ord pos 20 24 (2*half) cap Lay End b n Member).
+ intros base bytes Own;destruct(Sep base bytes Own)as(HT & HK & HN & HO);destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
End QcLT.

Module Qa37.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import QqB Qado Qb6.
Import Qfe Qa0 Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavU QdA Qbdk Qr2 Qhw Qa35 QaN Qbdl QdP QhT Qcb Qap.
Import Qoj QFo QEj Qbv.
Import Qad2 Q3S.
Import QadD.
Import QcN QAl.
Import Qak Qav QIO QbFD Qa0n QbO4 QbO5.
Import SourceSemantics.
Local Opaque guestAst.
Import QWL Qi8.
Import QaXE QbJ Qi9 QW7 Q2W QIO QaiW QFo.
Import QbKs QaAh Qb00 Qao5 QSO Q6L Qpt.
Import QHm QZ QY Qaj Qam QcLS QaNa QcLT Qce.
Theorem returning_append_owned {F}(s t:state 64 F) hp bo arr idx bs tab (owns:word 64->N->Prop) len rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")len ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo 56 arr ->leaf_table_slot s bo 64 idx ->
w2n bo+72<=w2n arr ->w2n arr+128<=w2n hp ->w2n idx<8 ->owns bo 72 ->owns arr 128 ->
owned_block_read_layout s hp bs tab owns -> evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
exists next,heap_ptr_at t next /\w2n hp+w2n len+8<=w2n next<=w2n heap_limit /\
globals t=globals s |+(strlit "heap_ptr",ValWord next) /\leaf_table_slot t bo 64 (idx+n2w 1)%w /\
leaf_table_slot t bo 56 arr /\owned_block_read_layout t next bs tab owns.
Proof.
intros M H Hi Len Bo A K Sp Fit Ix Out Arr Rows Run.
destruct(appended_payload_frame s t hp len rv M H Hi Len Run)as(pub & fin & next & Publish & Mt & Gt & Gp & Dom & Byte & Blob & Nn & Room & Limit & Keep).
assert(Fields:forall off w,off+8<=72 ->leaf_table_slot s bo off w ->leaf_table_slot pub bo off w).
{ intros off w Inside(D & W);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(appended_descriptor_frame pub fin bo arr idx hp len rv Bp (Fields 56 arr ltac:(lia) A)(Fields 64 idx ltac:(lia) K) Blob Nn Ne Publish)as(G & Count & Mem).
assert(Gl:globals t=globals s |+(strlit "heap_ptr",ValWord next))by(now rewrite Gt,G,Gp).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Prior:forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a).
{ intros a Low X Y Z;rewrite Mt,Mem by assumption;exact(Keep a Low). }
exists next;split;[unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Gl|split]]].
- split;[rewrite D;exact(proj1 K)|unfold gas_cell;rewrite Mt;exact Count].
- split.
+ split;[rewrite D;exact(proj1 A)|unfold gas_cell;rewrite Prior;[exact(proj2 A)|rewrite Off by lia;lia|exact Ne| |]].
all:intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
+ apply(enlarge_block_cap t hp next bs tab owns);[|lia].
apply(owned_block_segments_frame s t hp bs tab owns Rows ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity) D B).
intros b n _ _ Stop Apart a [Lo End].
destruct(Apart bo 72 Out)as[O|O];destruct(Apart arr 128 Arr)as[Away|Away];apply Prior;try lia;
intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
Qed.
End Qa37.

Module Qcij.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe0 QrI Qbm QaV Qat.
Import panLang.
Import QhN Qao4 QnX Qa3 QgG Qbn.
Import Qaw3.
Import QaAH QtR.
Import SourceSemantics.
Import Qao QY Qce Qbv QaS QaoA QMp QdV Qbb Qcb Qhe Qpf Qab QIy Qqt QcU.
Import Qai.

Import Qb6 Qe3 QdP Qb8y QaBC QaBB Qs2 Qah.

Local Opaque guestAst guest_table.
Import Qia QAl QU6 QTV Qfg Qcg Qbb Qdd.
Theorem witness_return_block_slice input ctxt s0 k sys en t base limit bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n limit<=w2n base ->block_read_layout en limit bs tab ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,heap_ptr_at t stop /\w2n base<=w2n stop<=w2n heap_limit /\block_read_layout t limit bs tab.
Proof.
intros D start Sys Site Hp Hi Within L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Ce.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & Bo & Nib & Older).
pose proof L as(B & Slot & Low & Gap & Fit & Status);rewrite B in Bo;injection Bo as <-.
destruct(returning_marked_heap_floor after_block_read en t (w2n base) rv Ce eq_refl eq_refl eq_refl (ex_intro _ base(conj Hp(conj(N.le_refl _) Hi))) Run)as(stop & H & Bound).
exists stop;split;[exact H|split;[exact Bound|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(block_read_owner_frame en t limit bs tab L);[|exact Dom|exact Byte|].
- exact(run_keeps_key _ _ (proj1 Qdd.block_pointer_after_init) (after_block_read,en) Ce eq_refl _ _ Run).
- intros a Above Below;apply(witness_word_kept en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi ltac:(lia) Nib);try assumption;lia.
Qed.
End Qcij.

Module QaOO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH QbU.
Import Qq4 Qe0 QrI Qbm QaV Qat.
Import panLang.
Import QhN Qao4 QnX Qa3 QgG Qbn.
Import Qaw3.
Import QaAH QtR.
Import SourceSemantics.
Import Qao QY Qce Qbv QaS QaoA QMp QdV Qbb Qcb Qhe Qpf Qab QIy Qqt QcU.
Import Qai.

Import Qb6 Qe3 QdP Qb8y QaBC QaBB Qs2 Qah.

Local Opaque guestAst guest_table.
Import Qia QAl QU6 QTV Qfg Qcg Qbb Qdd.
Import Qqg.
Theorem returned_witness_heap_words input ctxt s0 k sys en t base bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->block_read_layout en base bs tab ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,heap_ptr_at t stop /\w2n base<=w2n stop<=w2n heap_limit /\block_read_layout t stop bs tab /\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Ce.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & Bo & Nib & Older).
pose proof L as(B & Slot & Low & Gap & Fit & Status);rewrite B in Bo;injection Bo as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(witness_word_kept en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en t (w2n base) rv Ce eq_refl eq_refl eq_refl (ex_intro _ base(conj Hp(conj(N.le_refl _) Hi))) Run)as(stop & H & Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(block_read_layout_larger t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(block_read_owner_frame en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(run_keeps_key _ _ (proj1 Qdd.block_pointer_after_init) (after_block_read,en) Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (after_block_read,en) Ce eq_refl _ _ Run).
Qed.
End QaOO.

Module Qa2Y.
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
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q81 QcC QJ0 Qaat Qau QaD Qbx Ql5 Qdq Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdi Qe4 QcO.
Import Qaa Qcf Qb9 QabR Qhk QcU.
Import Qaa8.
Import QqB Qado Qb6.
Import Qfe Qa0 Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavU QdA Qbdk Qr2 Qhw Qa35 QaN Qbdl QdP QhT Qcb Qap.
Import Qoj QFo QEj Qbv.
Import Qad2 Q3S.
Import QadD.
Import QAl.
Import Qav Qak Qaf QaY QTV.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import QZ Qcij Qfg Qia QJa QU5 QcN.
Import Qi9 QRR QVy QHm Q2W QaOO Qcuz QCX Qbb Qah QkX.
Import QaY2.
Definition request_system_body (checked:bool):=if checked then function_body guestFn_process_checked_system_transaction else function_body guestFn_process_unchecked_system_transaction.
Theorem request_system_owned_lookup (checked:bool) input ctxt s0 k sys st t key rv lower cap hp bs tab owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(request_system_body checked)sys ->
reached(request_system_body checked)sys block_lookup_tail st ->
has_word sys(strlit "target")key ->has_word st(strlit "addr")key ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
owned_block_read_layout st cap bs tab owns ->w2n cap+24<=w2n hp ->
heap_ptr_at st hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\owned_block_read_layout t stop bs tab owns /\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals st)(strlit "ts") /\
forall a,w2n cap<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Site)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail st st t key rv (reached_root _ _) (proj1 Ms) Key Run)as[Frame|(en & fin & before & last & v & At & Frame & KeyE & Mark & Next & _ & After & End & Exit)].
- exists hp;split;[change(heap_ptr_at(state_frame t)hp);rewrite Frame;exact Hp|split;[lia|split]].
+ change(owned_block_read_layout(state_frame t)hp bs tab owns);rewrite Frame;exact(enlarge_block_cap st cap hp bs tab owns Rows ltac:(lia)).
+ split;[change(FLOOKUP(globals(state_frame t))(strlit "ts")=FLOOKUP(globals(state_frame st))(strlit "ts"));rewrite Frame;reflexivity|intros a _ _;change(memory(state_frame t)a=memory(state_frame st)a);rewrite Frame;reflexivity].
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact Ms).
assert(Re:owned_block_read_layout en cap bs tab owns)by(change(owned_block_read_layout(state_frame en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs & Slot & Low & Gap & Fit & _).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(checked_target_before_block input ctxt s0 k sys key D Root Target)|exact(initialized_system_target_before_block input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner & Bo & Older).
pose proof(reached_trans _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")after_init_name(request_system_body checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 QkX.block_pointer_after_init) _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) C MarkSite)),Bo in Bs;injection Bs as <-.
destruct(record_owned_block_read en fin hp owner tab key v owns Me (enlarge_block_cap en cap hp owner tab owns Re ltac:(lia)) He Al Hi Bounds KeyE (older_block_key en hp tab key ltac:(lia) ltac:(lia)) Mark)as(markhp & Hm & Am & Span & Rm).
pose proof(proj1(block_mark_dispatch_words en fin cap owner tab hp v Me (owned_block_layout_forget _ _ _ _ _ Re) He Hi Room Mark))as KeepMark.
assert(Rb:owned_block_read_layout before markhp owner tab owns)by(change(owned_block_read_layout(state_frame before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:heap_ptr_at before markhp)by(change(heap_ptr_at(state_frame before)markhp);rewrite Next;exact Hm).
pose proof(reached_return_time _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(checked_witness_heap_words input ctxt s0 k sys before last markhp owner tab lower rv D Root (reached_trans _ _ _ _ _ _ Site After) Hb (proj2 Span) (owned_block_layout_forget _ _ _ _ _ Rb) U P End ltac:(lia))|exact(returned_witness_heap_words input ctxt s0 k sys before last markhp owner tab lower rv D Root (reached_trans _ _ _ _ _ _ Site After) Hb (proj2 Span) (owned_block_layout_forget _ _ _ _ _ Rb) U P End ltac:(lia))]):exists stop,heap_ptr_at last stop /\ w2n markhp<=w2n stop<=w2n heap_limit /\block_read_layout last stop owner tab /\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop & H & Lim & L & Ts & Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom & _ & Byte & _).
assert(Rl:owned_block_read_layout last markhp owner tab owns)by(apply(block_middle_frame before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact H|split;[lia|split]].
+ change(owned_block_read_layout(state_frame t)stop owner tab owns);rewrite Exit;exact(enlarge_block_cap last markhp stop owner tab owns Rl (proj1 Lim)).
+ split.
* change(FLOOKUP(globals(state_frame t))(strlit "ts")=FLOOKUP(globals(state_frame st))(strlit "ts"));rewrite Exit,<-Frame.
change(FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Ts.
change(FLOOKUP(globals(state_frame before))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Next.
exact(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (function_body guestFn_record_pre_state_read,en)(proj1 Me) (proj2(block_read_keys _ (or_introl eq_refl))) _ _ Mark).
* intros a Lo Top;change(memory(state_frame t)a=memory(state_frame st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by lia;change(memory(state_frame before)a=memory en a);rewrite Next;exact(KeepMark a Lo Top).
Qed.
End Qa2Y.

Module Qe2.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import QDd Qa0i QaYY Qae Qad QaB QaZ.
Import Qa36 QazN QaA QZ Qpt QRR QHm QU.
Import Qao QaNa QaD Qa37 QaSA QapE Qao5 QaXE Qi9 QSO Q6L QG QJ Qaf Qau Qcz Qab Qa2Y.
Local Abbreviation append_body:=(function_body guestFn_requests_append).
Definition request_output_regions buf bo arr b n:=
system_key_region buf b n \/ (b=bo /\n=72) \/ (b=arr /\n=128).


Lemma append_returns_scalar_length {F}(s t:state 64 F) rv:
evaluate(append_body,s)=(Some(panSem.Return rv),t) ->exists n,has_word s(strlit "n")n.
Proof.
intro Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & _).
change(extra.OPT_MMAP(eval s)[append_size]=Some vs)in Args.
cbn[extra.OPT_MMAP append_size loc eval]in Args.
destruct(FLOOKUP(locals s)(strlit "n"))as[[[n]| |]|]eqn:N in Args;try discriminate Args;exists n;exact N.
Qed.
End Qe2.

Module QmF.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qafa Qc4 Qb1 Qfz.
Import QdN QcV Qac.
Import QSO Qi9 Q2W Qoj Qcd Qaz.
Import Qe2 Qdr.
Definition request_output_state {F}(s:state 64 F) bo arr idx :=
exists hp buf bs tab,heap_ptr_at s hp /\ FLOOKUP(globals s)sk_key=Some(ValWord buf) /\
88<=w2n buf /\w2n bo+88<=w2n arr /\output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] /\
owned_block_read_layout s hp bs tab (request_output_regions buf bo arr).
End QmF.

Module QtI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbF Qah Qay QaV Qce Qbb Qbr QQ Qaf QJ Qaa QG Qbv Qch QdV Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Example output_init_after_tail:
forallb(cut_entry tail_marker alloc_output_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker alloc_output_mark safe_before_init QG.entry_call=true /\
before_cut tail_marker alloc_output_mark safe_before_init output_init=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_init_observer:
forallb(excluded_entry alloc_output_mark Qce.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_key_before_output {F}(start s:state 64 F) hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start output_init s ->heap_ptr_at s hp ->
exists key,w2n key+64<=w2n hp /\forall p u,reached output_init s p u ->FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(initialized_tail_storage_key start st M Base Reach)as(key & Buf & Floor).
destruct(observed_output_floor alloc_output_mark initialized_attempt_tail st s output_init (w2n key+64)
output_init_observer C (proj1(proj2 initialized_tail_checked)) Floor Sub eq_refl)as(old & Ptr & Bound & Hi).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
exists key;split;[exact Bound|intros p u R];destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ C Stable (reached_trans _ _ _ _ _ _ Sub R)));exact Buf.
Qed.
End QtI.

Module QaE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QU QN Qae Qat QaL Qha.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa3 Qfa QchD QbU Qbv QQ Qad.
Definition journal_capacity:N:=524288.
Definition journal_bytes:N:=journal_capacity*32.
Definition journal_globals g (buf log stop:word 64):=
FLOOKUP g(strlit "sk_buf")=Some(ValWord buf) /\FLOOKUP g(strlit "journal")=Some(ValWord log) /\
FLOOKUP g(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP g(strlit "heap_ptr")=Some(ValWord stop).
Lemma journal_tail_layout {F}(s t:state 64 F)buf ret:
mapped s ->heap_ptr_at s buf ->w2n buf<=w2n heap_limit ->
evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->
exists log stop,journal_globals(globals t)buf log stop /\w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n stop<=w2n heap_limit.
Proof.
intros M H Hi Run;destruct(returning_sequence sk_alloc after_key_alloc s t ret eq_refl Run)as(a & Key & Rest).
set(log:=heap_next buf(n2w 64));destruct(allocate_global_layout s a (strlit "sk_buf")64 buf (proj1 M)H Hi eq_refl Key)as(Gap & Limit & _ & Ga);fold log in Gap,Limit,Ga.
destruct(returning_sequence (Assign Global(strlit "journal_cap")(Const(n2w journal_capacity))) _ a t ret eq_refl Rest)as(b & AssignCap & More).
change(evaluate(Assign Global(strlit "journal_cap")(Const(n2w journal_capacity)),a)=(None,b))in AssignCap.
rewrite evaluate_eqn in AssignCap;cbn[evaluate_body eval]in AssignCap;destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
set(b:=set_global(strlit "journal_cap")(ValWord(n2w journal_capacity))a)in *.
destruct(returning_sequence (allocated_global "journal"(Panop panLang.Mul[Var Global(strlit "journal_cap");Const(n2w 32)])) _ b t ret eq_refl More)as(c & Alloc & End).
assert(Cap:FLOOKUP(globals b)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(unfold b;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gl:globals b=(globals a |+ (strlit "journal_cap",ValWord(n2w journal_capacity))))by reflexivity.
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord log))by(rewrite Gl,Ga;repeat rewrite FLOOKUP_UPDATE;reflexivity).
assert(ConstAlloc:evaluate(allocate_global_bytes(strlit "journal")journal_bytes,b)=(None,c)).
{ unfold allocated_global in Alloc;unfold allocate_global_bytes;rewrite evaluate_eqn;rewrite evaluate_eqn in Alloc;cbn[evaluate_body extra.OPT_MMAP eval]in Alloc|-*;rewrite Cap in Alloc;exact Alloc. }
set(stop:=heap_next log(n2w journal_bytes));destruct(allocate_global_layout b c (strlit "journal")journal_bytes log (eq_trans(evaluate_code_invariant _ _ _ _ Key)(proj1 M)) Hb Limit eq_refl ConstAlloc)as(Span & Bound & _ & Gc);fold stop in Span,Bound,Gc.
destruct(returning_sequence (Assign Global(strlit "journal_n")(Const(n2w 0))) _ c t ret eq_refl End)as(d & N & Tail).
destruct(returning_sequence (Assign Global(strlit "ts")(Const(n2w 0))) _ d t ret eq_refl Tail)as(e & T & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _ <-.
rewrite evaluate_eqn in T,N;cbn[evaluate_body eval]in T,N;destruct(is_valid_value _ _ _ _)in T;[injection T as <-|discriminate T];destruct(is_valid_value _ _ _ _)in N;[injection N as <-|discriminate N].
exists log,stop;split;[|exact(conj Gap(conj Span Bound))].
unfold journal_globals;cbn[empty_locals set_locals set_global set_globals globals];rewrite Gc,Gl,Ga;repeat rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
End QaE.

Module QbO6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbv Qaw3 Qce QaL Qem Qa3 QjB Qae Qad QaN Qag Qah QcB Qaf QgG Qab Qdj QaA Qq4 Qat.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaE Qfa.
Theorem returned_initializer_journal {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf log stop,journal_globals(globals t)buf log stop /\w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n stop<=w2n heap_limit.
Proof.
intros M Base Site Run.
destruct(checked_prefix_path _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u & last & Path & At & _ & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(final & E & Eq).
rewrite Run in E;injection E as <-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached QG.entry_call start sk_alloc u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(source_selected_heap sk_alloc_mark (proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u sk_alloc M Base (buffer_alloc_selected _ _) Here)
as(hp & H & _ & Lim & _).
destruct(journal_tail_layout u last hp ret (path_mapped _ _ _ _ M At) H Lim Body)as(log & stop & Facts).
exists hp,log,stop;exact Facts.
Qed.
End QbO6.

Module QfL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbF QT Qah QaV Qbb QaE Qbr QQ Qaf QJ QeG QaN QbN QbO6 Qbm Qaa QN QG QtI Qbv Qch Qcz Qad Qao Qau Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Theorem initialized_tail_journal {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start initialized_attempt_tail st ->
exists buf log stop,journal_globals(globals st)buf log stop /\w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n stop<=w2n heap_limit.
Proof.
intros M Base Site.
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(returned_initializer_journal start _ last v M Base E Run).
Qed.
Definition fixed_journal_global key:=keeps_key key after_init_name initialized_attempt_tail=true /\
forallb(Qah.entry_ok key after_init_name)(functions guestAst)=true.
Example journal_globals_fixed:fixed_journal_global(strlit "journal") /\fixed_journal_global(strlit "journal_cap").
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem journal_before_block_output {F}(start s:state 64 F) hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start output_init s ->heap_ptr_at s hp ->
exists buf log,w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n hp /\
forall p u,reached output_init s p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP(globals u)sk_key=Some(ValWord buf).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(initialized_tail_journal start st M Base Reach)as(buf & log & stop & (Sk & J & Cap & Ptr) & Gap & Low & Limit).
assert(Floor:allocated_through(w2n log+journal_bytes)(globals st))by(exists stop;auto).
destruct(observed_output_floor alloc_output_mark initialized_attempt_tail st s output_init (w2n log+journal_bytes)
output_init_observer C (proj1(proj2 initialized_tail_checked)) Floor Sub eq_refl)as(old & P & Bound & Hi).
unfold heap_ptr_at in H;rewrite H in P;injection P as <-.
exists buf,log;split;[exact Gap|split;[exact Bound|]];intros p u R.
pose proof(reached_trans _ _ _ _ _ _ Sub R)as Here.
assert(Keep:forall key,fixed_journal_global key ->FLOOKUP(globals u)key=FLOOKUP(globals st)key).
{ intros key [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ C Stable Here)). }
destruct journal_globals_fixed as[J0 Cap0];rewrite(Keep _ J0),(Keep _ Cap0).
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _);rewrite(Keep sk_key(conj Stable Table));auto.
Qed.
End QfL.

Module Qak4.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import QbO3 QbBK QbF Qgj QFi Qdy Qai QsZ Qiy QlA Qih.
Import QJj Qdj Qawd QuZ QZ Qae Qal4 QaD.
Import alignment.


Import QtI QfQ Qoj.
Example output_tail_keeps_record:
forallb(Qah.entry_ok (strlit "bo") outside_block_execution)(functions guestAst)=true /\
keeps_key(strlit "bo")outside_block_execution output_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initialized_key_before_block_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists key bo bs,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n bo /\FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
destruct(storage_key_before_output start s bo M (declaration_base _ _ _ D) At (proj1 P))as(key & Order & Stable).
destruct Tab as(bs & tab & Bs & Slot & Lo & Fit & Top & Rest).
exists key,bo,bs;split;[exact(Stable _ _ R2)|].
assert(Ct:code t=guest_table)by(exact(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) E3) E4)).
split;[|split;[exact Order|split;[|lia]]].
- rewrite(proj2(reached_keeps_key _ _ (proj1 output_tail_keeps_record) _ _ _ _ Ct (proj2 output_tail_keeps_record) R4));exact Bo.
- rewrite(proj2(reached_keeps_key _ _ (proj1 Qoj.block_pointer_after_init) _ _ _ _ Ct (eq_refl:keeps_key(strlit "bs")after_init_name output_tail=true) R4));exact Bs.
Qed.
End Qak4.

Module QboA.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import QbO3 QbBK QbF Qgj QFi Qdy Qai QsZ Qiy QlA Qih.
Import QJj Qdj Qawd QuZ QZ Qae Qal4 QaD.
Import alignment.


Import QtI QfQ Qoj.
Import QfL QaE Qak4.
Theorem initialized_journal_before_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists key log bo,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals sys)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
destruct(journal_before_block_output start s bo M (declaration_base _ _ _ D) At (proj1 P))as(key & log & Order & Bound & Stable).
destruct(Stable _ _ R2)as(J & Cap & Sk).
assert(Ct:code t=guest_table)by(exact(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) E3) E4)).
exists key,log,bo;split;[exact Sk|split;[exact J|split;[exact Cap|split;[|exact(conj Order Bound)]]]].
rewrite(proj2(reached_keeps_key _ _ (proj1 output_tail_keeps_record) _ _ _ _ Ct (proj2 output_tail_keeps_record) R4));exact Bo.
Qed.
End QboA.

Module Qb2.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qafa Qc4 Qb1 Qfz.
Import QdN QcV Qac.
Import QSO Qi9 Q2W Qoj Qcd Qaz.
Import Qe2 Qdr.
Import QaSA QmF QboA QaE.
Definition journal_output_regions key log bo arr b n:=request_output_regions key bo arr b n \/ (b=log /\n=journal_bytes).
Definition journal_output_state {F}(s:state 64 F)bo arr idx:=
exists hp key log bs tab,heap_ptr_at s hp /\FLOOKUP(globals s)sk_key=Some(ValWord key) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
88<=w2n key /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\
output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] /\owned_block_read_layout s hp bs tab (journal_output_regions key log bo arr).
Lemma journal_output_forget {F}(s:state 64 F)bo arr idx:journal_output_state s bo arr idx ->request_output_state s bo arr idx.
Proof.
intros(hp & key & log & bs & tab & H & Sk & J & Cap & Low & Before & End & Gap & Out & Rows).
exists hp,key,bs,tab;split;[exact H|split;[exact Sk|split;[exact Low|split;[exact Gap|split;[exact Out|]]]]].
exact(block_ownership_restrict _ _ _ _ _ _ (fun b n P=>or_introl P) Rows).
Qed.
Theorem beacon_journal_from_layout input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall b hdr bo arr,reached QG.entry_call start beacon_call_site b ->reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
block_output_layout b hdr bo ->w2n bo+88<=w2n arr ->output_fields b bo(w2n arr+128)[(56,arr);(64,n2w 0)] ->
exists first,reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\journal_output_state first bo arr(n2w 0).
Proof.
intros D start Cut U P b hdr bo arr Visit Next Layout Gap Out.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(direct_system_entry beacon_args after_beacon b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & Frame & Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:block_output_layout first hdr bo)by(change(block_output_layout(state_frame first)hdr bo);rewrite Frame;exact Layout).
assert(O:output_fields first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(output_fields(state_frame first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog & Low & Floor & Table).
destruct(initialized_system_key_address input ctxt s0 k first _ first D Root (reached_root _ _))as(bs & B & K).
pose proof Table as(q & tab & G & Slot & Sp & TabGap & Fit & _ & Tight & Empty);rewrite B in G;injection G as <-.
set(key:=block_key_address bs)in *.
assert(Initial:sponge_block_table first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp & H & Fits & High).
destruct(initialized_journal_before_output input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v & m & u & R & _ & Eq & _ & Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(path_clock_bound _ _ _ _ Reach);lia]) U P)as(key0 & log & bo0 & Sk & J & Cap & Bo0 & Before & Past).
rewrite K in Sk;injection Sk as <-;rewrite Bog in Bo0;injection Bo0 as <-.
assert(Own:exists bs' tab',owned_block_read_layout first hp bs' tab'(journal_output_regions key log bo arr)).
{ destruct(N.le_ge_cases(w2n key)(w2n hdr))as[Le|Le].
- apply(older_empty_block_owned first key hp _ Initial ltac:(lia));intros u n [[[-> _]|[[-> _]|[-> _]]]|[-> _]];lia.
- apply(older_empty_block_owned first hdr hp _ Table ltac:(lia));intros u n [[[-> _]|[[-> _]|[-> _]]]|[-> _]];lia. }
destruct Own as(q & t & Rows);pose proof(proj1 Rows)as Bq;rewrite B in Bq;injection Bq as <-.
exists first;split;[exact At|split;[exact Frame|split;[exact Which|]]].
assert(KeyLow:88<=w2n key)by lia.
exists hp,key,log,bs,t;exact(conj H(conj K(conj J(conj Cap(conj KeyLow(conj Before(conj Past(conj Gap(conj O Rows))))))))).
Qed.
End Qb2.

Module Qgr.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import QeI Qaz.
Theorem initialized_beacon_table_groups input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b hdr bo arr pl rows n bs,reached QG.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\block_output_layout b hdr bo /\w2n bo+88<=w2n arr /\output_fields b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables b bs /\installed_builder_regions b (w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_cleared_block_group input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & pl & rows & n & bs & At & From & Bo & Low & Room & P & O & Tab & Below & W & Zero & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(prepare_request_allocation s sys bo Ms F0 From)as(u & First & Ru & Fu).
destruct(publish_request_array u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v & arr & Second & Rv & Gap & Fv).
pose proof(reached_trans _ _ _ _ _ _ First Second)as Both.
destruct(request_array_reaches_builder v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb & Third & Rb & Fb).
pose proof(reached_trans _ _ _ _ _ _ Both Third)as ReachB.
destruct(prefix_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(old_input_frame s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:initial_block_tables b bs).
{ apply(initial_block_tables_frame s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(same_builder_initialization s b bb (proj1 Ms) B ReachB)as Eq;subst bb.
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_table _ _ hdr bo Mb A Kept H)as Layout;pose proof(returning_bal_fields _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(returning_builder_regions _ _ _ Mb A (proj1(proj2(proj2 Fb))) H)as(Builder & lo & Limit & Pt & Bt & Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with installed_builder_regions ?st _=>set(post:=st)in * end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(old_input_frame b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:initial_block_tables post bs)by(apply(initial_block_tables_frame b post bs Gb Dom);intros;apply Kt;lia).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qgr.

Module Qet.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Theorem first_beacon_table_groups input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b first (hdr:word 64) bo arr pl rows n bs,reached QG.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
journal_output_state first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\w2n hdr<=w2n bo /\initial_block_tables first bs /\installed_builder_regions first (w2n arr+128).
Proof.
intros D start Sys Cut U P.
destruct(initialized_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)as(b & hdr & bo & arr & pl & rows & n & bs & Visit & Next & Layout & Gap & Out & W & KeyEnd & Group & Builder).
destruct(beacon_journal_from_layout input ctxt s0 k sys lower D Cut U P b hdr bo arr Visit Next Layout Gap Out)as(first & At & Frame & Which & J).
exists b,first,hdr,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact KeyEnd|split;[exact(proj1(proj2 Layout))|]]]]]]]].
change(initial_block_tables(state_frame first)bs /\installed_builder_regions(state_frame first)(w2n arr+128));rewrite Frame;exact(conj Group Builder).
Qed.
End Qet.

Module QdC.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QaD QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM QY.
Import Qg5 QQi QPZ.
Import Qjq QCW.
Import QVx.

Import Qeb Qb9.


Import QaJI QaJ Qdl QaR Qbw Qjb Qax.
Import Qi7 QjB.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Import Qa3 QaA QaT QgO.
Import QaI8 QaKq Qah QiS.
Import Qd3 QaKn.
Lemma builder_extent {F}(s:state 64 F) rows buf:
forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rs IH];intros lo H;[exact H|destruct H as(hi & _ & R & _ & H);specialize(IH hi H);lia]. Qed.
Lemma builder_table_at {F}(s:state 64 F)lo buf rows row:
initialized_builder_tables s lo buf rows ->List.In row rows ->
exists tab last,FLOOKUP(globals s)(builder_name row)=Some(ValWord tab) /\w2n lo<=w2n tab /\w2n tab+88<=w2n last<=w2n buf /\
empty_owned_table s last tab(builder_size row)(builder_stride row)no_segments.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Init In;[contradiction|].
destruct Init as(hi & Root & Room & New & More).
destruct In as[<-|In].
- exists lo,hi;split;[exact Root|split;[lia|split;[pose proof(builder_extent s rs buf hi More);lia|exact New]]].
- destruct(IH hi More In) as(tab & last & R & L & Bound & E).
exists tab,last;split;[exact R|split;[lia|auto]].
Qed.
Definition with_builder_buffer (regions:word 64->N->Prop)(buf b:word 64)n:=regions b n \/(b=buf /\n=64).


Lemma builder_query_covered regions buf size:
size<=60 ->aligned 3 buf ->w2n buf+64<=dimword 64 ->
forall a,query_words buf size a ->exists b n,with_builder_buffer regions buf b n /\contained_word b n a.
Proof.
intros Limit A Fits a (j & J & ->);exists buf,64;split;[right;auto|].
unfold contained_word;rewrite(query_cell_address buf size j ltac:(lia) J).
apply aligned_w2n in A;change(w2n buf mod 8=0) in A.
pose proof(N.div_mod (w2n buf) 8 ltac:(discriminate));lia.
Qed.
End QdC.

Module Qcq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Import QRR QWz.
Import Q2W Qg5 Qi7.
Import alignment.
Import QcS Qcf Qej QcE QaD.
Import QaX.
Import Qgx.
Import Qi9 QaJ Qb9.
Import Qar Qbj.
Lemma same_table_members {F}(s:state 64 F) hp owns xs ys:
(forall r,List.In r ys ->List.In r xs) ->instance_group s hp owns xs ->instance_group s hp owns ys.
Proof. intros In (A & B);split;[intros r I;exact(A _ (In _ I))|intros r q I J;exact(B _ _ (In _ I)(In _ J))]. Qed.
Lemma group_data_frame {F}(s t:state 64 F) hp stop owns rows:
instance_group s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
instance_group t stop owns rows.
Proof.
intros(Items & Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(table_contents_frame s t hp stop _ _ _ (table_lanes r)_ Rep Grow Width eq_refl Dom Byte (fun b n a=>W r b n a In)).
Qed.
Lemma group_older_frame {F}(s t:state 64 F)hp stop owns rows:
instance_group s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall b n,owns b n ->~(w2n b<=w2n a<w2n b+n)) ->memory t a=memory s a) ->
instance_group t stop owns rows.
Proof.
intros Gr Grow D B W;apply(group_data_frame s t hp stop owns rows Gr Grow D B);intros r seg bytes a In S [Lo Hi].
destruct(proj1 Gr r In)as(Ready & Away);destruct(instance_span s hp r seg bytes Ready S)as(_ & End).
apply W;[lia|intros b n O;destruct(Away b n seg bytes O S);lia].
Qed.
End Qcq.
