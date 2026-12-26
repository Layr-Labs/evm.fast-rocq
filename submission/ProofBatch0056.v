From Candidate Require Import ProofBatch0022 ProofBatch0021 ProofBatch0009 ProofBatch0003 ProofBatch0006 ProofBatch0000 ProofBatch0014 ProofBatch0013 ProofBatch0018 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0010 ProofBatch0023 ProofBatch0026 ProofBatch0025 ProofBatch0012 ProofBatch0035 ProofBatch0024 ProofBatch0034 ProofBatch0036 ProofBatch0007 ProofBatch0028 ProofBatch0033 ProofBatch0038 ProofBatch0040 ProofBatch0054 ProofBatch0046 ProofBatch0039 ProofBatch0011 ProofBatch0029 ProofBatch0043 ProofBatch0045 ProofBatch0053 ProofBatch0048 ProofBatch0049 ProofBatch0047 ProofBatch0005 ProofBatch0037 ProofBatch0044 ProofBatch0055 ProofBatch0032 ProofBatch0042 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0020 ProofBatch0041 ProofBatch0008 ProofBatch0027 ProofBatch0030 ProofBatch0031 ProofBatch0019.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module Qze80.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qz6ce Qzd8a Qzd8d Qz6de Qz984 Qz2e4.
Theorem dispatch_message_store_away {F}(en s:state 64 F) ev msg addr a e dst value:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_message_write(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(dispatch_message_store_argument en s ev msg (Store a e) C Ev D Cell At Mark) as M.
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad) At Mark value Value) as(w & ->).
destruct(dispatch_message_offset a e Mark) as(i & In & ->).
rewrite(increment_eval s _ msg _ M) in Dest;injection Dest as <-;split;[|exact Logic.I].
exact(Away i In).
Qed.
Lemma direct_dispatch_away {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(dispatch_message_store_away en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
End Qze80.

Module Qze81.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qz6ce Qzd8a Qzd8d Qz6de Qz984 Qz2e4.
Import Qze80.

Import asm.
Import Qzdd5 Qz60 Qz2a0.
Import panLang.
Definition delegation_arm:=match delegation_guard_tail with Seq(If _ p _) _=>p|_=>panLang.Skip end.
Definition after_delegation_test:=match delegation_guard_tail with Seq _ p=>p|_=>panLang.Skip end.
Definition delegation_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "da"))(Const(n2w 0)).
Example delegation_tail_shape:delegation_guard_tail=Seq(If delegation_test delegation_arm panLang.Skip)after_delegation_test.
Proof. reflexivity. Qed.
Definition dispatch_final_leaf(p:prog 64):=pure_statement p ||match p with Store a e=>dispatch_direct a e|_=>false end.
Example dispatch_final_check:invariant_check dispatch_final_leaf (fun f=>bool_decide(f=strlit "compute_jumpdests")) after_delegation_test=true.
Proof. vm_compute;reflexivity. Qed.
End Qze81.

Module Qze82.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Import asm.
Import Qz685 Qz661.
Import Qz686 Qz662 Qz50.
Import Qz687 Qz153 Qz51.
Import Qz689 Qz65b Qz65a Qz65c Qz154 Qz5f7 Qz5ed.
Import Qz15a Qz586 Qz68a Qz15b Qz5a8 Qz63 Qz183 Qz157 Qz186 Qz46 Qz638 Qz688 Qz43.
Import lemmas.
Import Qz161.
Import Qz152 Qzda Qz464.
Local Abbreviation has_body := (function_body guestFn_htab_has).
Local Abbreviation find_body := (function_body guestFn_htab_find_leaf).
Local Opaque evaluate guest_table.






Lemma warm_lookup_data_frame {F}:@preserves_data F (function_body guestFn_is_warm_address).
Proof. apply(arithmetic_read_only_sound _ (arithmetic_reader_sound 3));vm_compute;reflexivity. Qed.
End Qze82.

Module Qze83.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Definition cold_access_tail:=local_tail dispatch_copy_rest.
Definition after_warming:=match cold_access_tail with Seq _ p=>p|_=>Skip end.
Definition fee_for (n:N):prog 64:=Call(Some(None,None))(strlit "charge_gas")[Const(n2w n)].
Definition delegated_warm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "daddr")]:prog 64.
Definition warm_test:exp 64:=Cmp asm.NotEqual(Var Local(strlit "warm"))(Const(n2w 0)).
Example cold_access_shape:dispatch_copy_rest=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "daddr")]cold_access_tail /\
cold_access_tail=Seq(If warm_test (fee_for 100)(Seq(fee_for 3000)delegated_warm))after_warming.
Proof. split;reflexivity. Qed.
End Qze83.

Module Qze84.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qz52c Qze83 Qz6b0 Qz681 Qz5c9 Qz5c7 Qz2a0 Qzda Qz152.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd77 Qzded Qzd6b Qz5c4 Qz9f7 Qz889 Qz66d Qz67b.
Lemma warm_message_setter_view {F}(s t:state 64 F) child tab key:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->evaluate(delegated_warm,s)=(None,t) ->
exists setter_entry fin rv,
state_frame setter_entry=state_frame s /\state_frame t=state_frame fin /\locals t=locals s /\
has_word setter_entry(strlit "t")tab /\has_word setter_entry(strlit "key")key /\
has_word setter_entry(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev (D & Slot) Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(returning_sequence warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:state_frame z=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.

Theorem warm_message_table {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->locals t=locals s /\message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M K Ev Slot MsgSlot G Bs Tx Fam Fit Q Run.
destruct(warm_message_setter_view s t child tab key M K Ev Slot Run)
as(setter_entry & fin & rv & Input & Output & Names & Table & Key & Value & SetCall).
assert(Gs:message_tables_owning setter_entry bs tx msg fence first owns).
{ change(message_tables_owning(state_frame setter_entry)bs tx msg fence first owns);rewrite Input;exact G. }
assert(Ms:mapped setter_entry).
{ change(mapped(state_frame setter_entry));rewrite Input;exact M. }
assert(SlotS:gas_cell setter_entry msg 152=Word tab).
{ change(gas_cell(state_frame setter_entry)msg 152=Word tab);rewrite Input;exact MsgSlot. }
set(row:=Build_record_table 152 20 24 4).
destruct(owned_message_record_set setter_entry fin bs tx msg fence first owns warm_fields row tab key (n2w 1) rv
Bs Tx Fam Gs (or_introl eq_refl) SlotS Ms Table Key Value Fit Q SetCall)as(Group & Keep).
split;[exact Names|split].
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Output;exact Group.
- intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a).
rewrite Output,<-Input;exact(Keep b len a O C).
Qed.
End Qze84.

Module Qze85.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Example delegation_alloc_shape:delegation_arm=dispatch_alloc. Proof. reflexivity. Qed.

Lemma delegation_copy_frame {F}(s t:state 64 F) dst:
mapped s ->has_word s(strlit "daddr")dst ->w2n dst+20<=dimword 64 ->evaluate(dispatch_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 20.
Proof.
intros M Key Room Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
cbn [dispatch_copy_args extra.OPT_MMAP eval] in Args;rewrite Key in Args;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(copied_range en z dst 20 ret eq_refl eq_refl ltac:(reflexivity) Room Body)as Cells;pose proof(memcpy_globals en z _ (proj1 M) Body)as Globals end.
split;[exact Loc|split;[change(globals(state_frame t)=globals s);rewrite Frame;exact Globals|]].
intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Cells a Away).
Qed.
End Qze85.

Module Qze86.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qze83 Qz46d Qz48e Qz95f Qz484 Qze7e Qz481 Qze79.
Lemma clean_dispatch_statement {F} p:evm_error_free dispatch_nonfee p=true ->@avoids_evm_error F p.
Proof. exact(evm_error_free_sound dispatch_nonfee (@no_dispatch_nonfee_error F) p). Qed.
Import Qz47e.
Lemma unary_exception {F}(s t:state 64 F)f name arg w body tag err:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(unary_statement f arg,s)=(Some(Exception tag err),t) ->
exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory t=memory last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[unary_statement evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_ && _)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
End Qze86.

Module Qze87.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.


Import Qzdd5 Qze85 Qze86 Qze79 Qze7e Qz481 Qz95f.
Lemma raised_after_nonfee {F} p q(s t:state 64 F)err:
code s=guest_table ->@avoids_evm_error F p ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Run;[injection E as -> <-;exfalso;exact(Safe _ _ _ C Run)|exists mid;auto].
Qed.


Lemma raised_delegation_choice {F} root (start s t:state 64 F)err:
reached root start delegation_guard_tail s ->code s=guest_table ->
evaluate(delegation_guard_tail,s)=(Some(Exception(strlit "EvmErr")err),t) ->
reached root start delegation_arm s /\ evaluate(delegation_arm,s)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros Site C Run;rewrite delegation_tail_shape in Site,Run.
pose proof(raise_before_suffix _ _ s t err C (clean_dispatch_statement after_delegation_test eq_refl) Run)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval s delegation_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
pose proof(branch_run delegation_test delegation_arm panLang.Skip s w G)as B.
destruct(negb _)eqn:Which in Branch,B;[split;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|exact B]|exact Branch]|rewrite evaluate_eqn in Branch;discriminate].
Qed.
End Qze87.

Module Qze88.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze85 Qze87 Qze79 Qze7e Qz482 Qze86 Qzd68 Qzd77.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F) k sh f args q err:
code s=guest_table ->@callee_avoids F f ->reached root start (DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\state_frame t=state_frame last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & Site & End & Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(binding_exit_view _ _ _ _ _ _ _ _ _ R E)as(vs & b & ls & rt & v0 & z & last & Args & Look & _ & Run & _ & Site & End & ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Definition delegation_copy_observation {F}(gate copied:state 64 F)hp stop:=
heap_ptr_at gate hp /\globals copied=globals gate |+(strlit "heap_ptr",ValWord stop) /\unchanged_around_bytes gate copied (w2n hp)20.
Theorem delegated_buffer_tables {F} (gate after:state 64 F) err bs tx msg fence first owns:
mapped gate ->message_tables_owning gate bs tx msg fence first owns ->evaluate(delegation_arm,gate)=(delegation_outcome err,after) ->
exists hp stop copied last,reached delegation_arm gate dispatch_copy_rest copied /\evaluate(dispatch_copy_rest,copied)=(delegation_outcome err,last) /\
state_frame after=state_frame last /\has_word copied(strlit "daddr")hp /\(aligned 3 hp /\w2n hp+24<=w2n stop /\delegation_copy_observation gate copied hp stop) /\
message_tables_owning copied bs tx msg fence first(add_interval owns hp stop).
Proof.
intros Mg G Run;pose proof(reached_root delegation_arm gate)as Visit;rewrite delegation_alloc_shape in Visit,Run;unfold dispatch_alloc in Visit,Run.
pose proof G as(hp & old & fresh & warm & Ptr & Al & Bound & _).
destruct(finished_delegation_bind _ _ _ _ _ _ _ _ _ err (proj1 Mg)(no_dispatch_nonfee_error (strlit "alloc")eq_refl)Visit Run)
as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Site & Body & Exit).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 Mg),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 Mg) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at gate p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Bound);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Mb:mapped before)by(exact(mapped_preserved _ _ _ _ Alloc Mg)).
assert(CopyTail:exists copied,evaluate(dispatch_copy,before)=(None,copied) /\evaluate(dispatch_copy_rest,copied)=(delegation_outcome err,last)).
{ destruct err as[e|];[exact(raised_after_nonfee _ _ _ _ e (proj1 Mb)(clean_dispatch_statement dispatch_copy eq_refl)Body)|exact(seq_done _ _ _ _ Body)]. }
destruct CopyTail as(copied & Copy & Tail).
assert(Key:has_word before(strlit "daddr")hp)by(unfold before,has_word;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(delegation_copy_frame before copied hp Mb Key ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals copied=globals gate |+(strlit "heap_ptr",ValWord stop))by(exact(eq_trans Globals Gl)).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
assert(Obs:delegation_copy_observation gate copied hp stop).
{ split;[exact Ptr|split;[exact BG|intros a Away;rewrite(Kept a Away);exact(f_equal(fun m=>m a)Mem)]]. }
exists hp,stop,copied,last;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Exit|split;[unfold has_word;rewrite Names;exact Key|split;[exact(conj Al(conj Room Obs))|]]]]].
apply(reserve_message_buffer gate copied bs tx msg fence first hp stop owns G Ptr).
- unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity.
- unfold stop,heap_next;apply aligned_align.
- exact(conj Room Limit).
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros a Fit;rewrite(Kept a)by(left;exact Fit);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qze88.

Module Qze89.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qz52c Qze83 Qz6b0 Qz681 Qz5c9 Qz5c7 Qz2a0 Qzda Qz152.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd77 Qzded Qzd6b Qz5c4 Qz9f7 Qz889 Qz66d Qz67b.
Import Qzde8 Qze84 Qze5.
Import Qze88.
Definition message_warm_handle {F}(s:state 64 F)child msg:=exists tab,FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) /\
gas_cell s child 168=Word tab /\gas_cell s msg 152=Word tab.
Lemma copied_warm_handle {F}(s t:state 64 F)child bs tx msg fence first owns hp stop:
frame_record child ->message_tables_owning s bs tx msg fence first owns ->message_warm_handle s child msg ->
delegation_copy_observation s t hp stop ->message_warm_handle t child msg.
Proof.
intros Fr (h & old & fresh & warm & H & _ & Hi & _ & _ & _ & MsgLo & Top & _) (tab & Ev & Slot & Field) (Ptr & Gl & Copy).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists tab;split;[rewrite Gl,FLOOKUP_UPDATE;exact Ev|split];unfold gas_cell;rewrite Copy;try assumption.
- right;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia.
- left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qze89.

Module Qze8a.
Import Qze77.
Import Qzd6b Qzde9.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qz5f5 Qzd86 Qz4ce Qz3a5 Qz5fa.
Import Qzdfe.
Import Qzde9.
Theorem returning_system_process_group_with_prefix input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en mid frame msg te before returned out tx log builder,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\has_word en(strlit "msg")msg /\empty_message en msg te /\
(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables en bs pl rows n bo arr tx log builder /\(exists fence first,active_message_tables en bs pl rows n bo arr tx log builder msg fence first) /\system_recipient_inputs en msg bs /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
exists wrapper entry hp stop,reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
state_frame entry=state_frame wrapper /\reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
active_block_transaction_tables entry bs pl rows n bo arr tx log builder /\table_heap_frame entry en hp stop.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_wrapper_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(wrapper & last & msg & tx & log & builder & Site & Wrap & Exit & Time & Msg & Order & G & fence & first & Warm).
pose proof(path_clock_bound _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(system_message_target start wrapper msg lower M (declaration_base _ _ _ D) Root U P ltac:(lia) Msg)as(ptr & Low & Region & Cell).
destruct(system_message_authorization input ctxt s0 k wrapper msg lower D Root U P ltac:(lia) Msg)as(te & _ & Gap & Sized & Link & Zero).
assert(Empty:empty_message wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0 & o0 & f0 & _ & _ & _ & _ & _ & B0 & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia) Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs & pc & ls & rt & val & returned & post & Args & Look & In & R & Post & Tail & EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity) L R))as(out & ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in * end.
assert(G0:active_block_transaction_tables entry bs pl rows n bo arr tx log builder)by exact G.
destruct(active_wrapper_process entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en & mid & frame & E & Body & Name & InitMsg & Good & h & stop & Prefix).
assert(WarmE:active_message_tables en bs pl rows n bo arr tx log builder msg fence first)by(exact(frame_message_tables entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:system_recipient_inputs en msg bs)by(exact(system_recipient_inputs_frame entry en msg bs h stop Inputs Prefix (message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as <-.
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder.
split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|]]]]].
split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply bind_same|split;[reflexivity|]]]]]].
exists wrapper,entry,h,stop;split;[exact WrapperSite|split;[reflexivity|]].
exact(conj In(conj E(conj R(conj G0 Prefix)))).
Qed.
End Qze8a.

Module Qze8b.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz2ff Qz17 Qz22 Qz437 Qz2f0 Qz2c9 Qz73e Qz9d5 Qz9c1 Qz60f Qz5f2 Qz5f Qz2f7 Qz9d6 Qz9df Qz4b9 Qz2ec Qz4b7 Qz2b2 Qzdb Qz46c Qz4d0 Qz6d7 Qz1 Qz46 Qz2a3 Qz196 Qz4ba Qz2ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qze5 Qz2b4.
Import Qz9e0 Qz843.
Import Qze89 Qzdf6 Qzdc8 Qzd91 Qzdc9.
Theorem opened_message_warm_handle input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start root_open x ->
Qz7e.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->has_word x(strlit "msg")msg ->gas_cell x msg 152=Word tab ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory x)msg i)+32<=scratchStart) ->
message_warm_handle t child msg.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached Qz1d.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[other ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & m & Arg & Msg);unfold has_word in Arg,Mx;rewrite Mx in Arg;injection Arg as <-.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "evm_empty") D Visit ltac:(cbn;auto))as Empty.
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L.
pose proof(returned_frame_open_length en t parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Fit.
destruct(heap_opened_snapshots input ctxt s0 k en t msg (n2w 0) (ValWord child) hp fp sp D Visit Kind Msg (conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) Sized Room Fit Tabs Run)as(ch & [= <-] & Global & (Addr & _) & _).
destruct(opening_heap_frame en t parent(n2w 0)msg hp fp sp _ Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Fit Ev Cur Kind Msg Run)as(_ & Keep & _).
exists tab;split;[exact Global|split].
- pose proof(load_cell_word t child 168)as Word;rewrite Addr in Word;unfold load_table in Word;change(gas_cell en msg 152=panSem.Word tab)in Slot;unfold gas_cell in Slot;rewrite Slot in Word;exact Word.
- unfold gas_cell;rewrite Keep;[exact Slot|rewrite frame_slot_offset by lia;lia].
Qed.
End Qze8b.

Module Qze8c.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qzd68.
Import Qz98e Qz5c9 Qz98d Qz67a Qz161 Qz9fd Qz9f7 Qzd77 Qzded.
Import Qzd6b.
Lemma message_access_handles {F}(s:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->
exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Group & _) i I.
assert(Row:exists row,List.In row message_access_rows /\record_offset row=i)by(destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]).
destruct Row as(row & R & <-);destruct(row_binding_member _ _ _ _ _ Warm R)as(pre & item & post & Eq & ((Dom & Field) & _)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span s hp item (table_address item) 88 (proj1(proj1 Group item Member)) ltac:(left;auto))as(_ & Fit).
exists(table_address item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
End Qze8c.

Module Qze8d.
Import Qzde9.
Import Qz162.
Import Qzdca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Import Qz196 Qze5.
Import Qz4d0 Qz6d7 Qz630 Qz9d3 Qz19d Qz9e0 Qz9df Qz1a3 Qz22 Qz60f Qz5f2 Qz2a3 Qz2c9 Qz2f7 Qz4b9 Qz50.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdc9 Qz9e1 Qzd87 Qz4ba Qz4be Qz4da Qzdb.
Import Qzd6a Qzde7 Qze69 Qz2a5 Qz2ff.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz843 Qze8b Qze89 Qze8c Qzd6b Qzd91.
Lemma active_process_open input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz7e.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
assert(Fb:empty_message b msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct(opened_system_environment_heap input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg te Bm Fb)as(Link & Env & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]].
pose proof G as(hp & old & fresh & H & Al & Hi & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply (f_equal (fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_access_handles s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_warm_handle input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab (proj1 Fb) Bm Slot Tabs).
Qed.
End Qze8d.

Module Qze8e.
Import Qz159.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2.
Import Qz6c3 Qzd8d Qzd8a.
Import Qz29e Qz384 Qz55b.

Import Qza12 Qzdcc Qz6c1.
Import Qze7b Qze7a Qzdd2.
Lemma empty_depth_finished_dispatch {F} raised(en t:state 64 F)ev msg te rv:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->evaluate(depth_prepare,en)=(preparation_outcome raised rv,t) ->
exists st fin v,reached depth_prepare en dispatch_body st /\state_frame st=state_frame en /\
evaluate(dispatch_body,st)=(preparation_outcome raised v,fin) /\state_frame t=state_frame fin.
Proof.
intros C Ev Dom Msg Env Zero Run;rewrite depth_message_origin,skip_before_eval in Run.
assert(Site:reached depth_prepare en depth_message_decl en).
{ rewrite depth_message_origin;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
unfold depth_message_decl in Run.
destruct(finished_decl _ _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
rewrite(frame_slot_read en ev 112 msg Ev Dom Msg)in Read;injection Read as <-.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word ms(strlit "msg")msg)by(unfold ms;apply bind_same).
assert(Here:reached depth_prepare en after_message_read ms).
{ eapply reached_child;[exact Site|unfold depth_message_decl;apply dec_run;[apply(frame_slot_read en ev 112 msg Ev Dom Msg)|reflexivity]]. }
rewrite depth_environment_shape in Tail,Here.
destruct(finished_decl _ _ _ _ _ _ _ _ Tail)as(v & z & Rd & R & ->).
pose proof Rd as Raw;unfold header_load in Rd;cbn[eval]in Rd;rewrite(increment_eval ms _ _ (n2w 8) M)in Rd;cbn[ValWord mem_load mem_load_f is_wf_shape]in Rd;destruct(classical_dec _)in Rd;[|discriminate Rd].
change(memory ms(msg+n2w 8)%w)with(gas_cell en msg 8)in Rd;rewrite Env in Rd;injection Rd as <-.
set(ts:=set_var(strlit "te")(ValWord te)ms)in *.
assert(A:reached depth_prepare en (Seq depth_authorizations dispatch_after_authorizations)ts).
{ eapply reached_child;[exact Here|apply dec_run;[exact Raw|reflexivity]]. }
rewrite authorization_shape in A,R.
assert(Z:forall w,eval ts auth_guard=Some(ValWord w) ->w=n2w 0)by(intros w Test;apply(zero_authorization_test ts te w);[unfold ts;apply bind_same|exact Zero|exact Test]).
pose proof(returning_zero_guard_reached_finished raised _ _ _ _ _ _ _ _ A Z R)as S.
pose proof(returned_past_zero_finished raised _ _ _ _ _ _ Z R)as Y.
change(evaluate(Seq Skip(Seq dispatch_discard depth_exit),ts)=(preparation_outcome raised rv,z))in Y;rewrite skip_before_eval in Y.
assert(B:reached depth_prepare en (Seq dispatch_discard depth_exit)ts).
{ eapply reached_child;[exact S|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(finished_dispatch_discard raised ts z rv C Y)as(entry & fin & val & Visit & Frame & Exec & Exit).
exists entry,fin,val;split;[exact(reached_trans _ _ _ _ _ _ B Visit)|exact(conj Frame(conj Exec Exit))].
Qed.
End Qze8e.

Module Qze8f.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qze7e Qze7a Qz482.
Lemma unary_finished_with_continuation {F} raised root (start s t:state 64 F) bind sh fn key tail callee psh val ret:
code s=guest_table ->@callee_avoids F fn ->reached root start (DecCall bind sh fn [Var Local key]tail) s ->
FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->has_word s key val ->
evaluate(DecCall bind sh fn [Var Local key]tail,s)=(preparation_outcome raised ret,t) ->
exists en fin v post last,reached root start callee en /\has_word en(strlit "addr")val /\state_frame en=state_frame s /\evaluate(callee,en)=(Some(panSem.Return v),fin) /\reached root start tail post /\evaluate(tail,post)=(preparation_outcome raised ret,last) /\state_frame post=state_frame fin /\state_frame t=state_frame last /\FLOOKUP(locals post)bind=Some v /\forall other,other<>bind ->FLOOKUP(locals post)other=FLOOKUP(locals s)other.
Proof.
intros Cs Safe At Decl K Run;destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ Cs Safe At Run)as(vs & p & ls & rt & v & z & u & Args & Lookup & Enter & Body & Post & Tail & Final).
cbn [extra.OPT_MMAP eval] in Args;unfold has_word in K;rewrite K in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?st)=_=>lazymatch type of Tail with evaluate(_,?post)=_=>exists st,z,v,post,u end end;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Body|split;[exact Post|split;[exact Tail|split;[reflexivity|split;[exact Final|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|intros other Diff;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]]]]]]]]].
Qed.
Theorem finished_system_recipient_site {F} raised root(start en t:state 64 F)child msg ret:
reached root start dispatch_body en ->
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->leaf_table_slot en child 112 msg ->
system_dispatch_inputs en msg ->evaluate(dispatch_body,en)=(preparation_outcome raised ret,t) ->
exists st last recipient,reached root start recipient_code_site st /\state_frame st=state_frame en /\has_word st(strlit "recipient")recipient /\
gas_cell en msg 24=panSem.Word recipient /\has_word st(strlit "msg")msg /\state_frame t=state_frame last /\evaluate(recipient_code_site,st)=(preparation_outcome raised ret,last).
Proof.
intros At C Ev (D & Cell) Inputs Run.
rewrite dispatch_reads_message in Run,At;destruct(finished_decl raised _ _ _ _ _ _ _ Run)as(val & last & Read & Tail & Exit1).
pose proof Read as Rmsg.
rewrite(frame_slot_read en child 112 msg Ev D Cell)in Read;injection Read as <-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Hit:reached root start dispatch_tail s)by(eapply reached_child;[exact At|apply dec_run;[exact Rmsg|reflexivity]]).
rewrite recipient_prefix in Tail,Hit.
pose proof(returning_zero_guard_reached_finished raised root start s last _ _ _ ret Hit (fun w=>system_dispatch_creation_guard s msg w M Inputs) Tail)as Decl.
pose proof(returned_past_zero_finished raised s last route_guard create_arm _ ret (fun w=>system_dispatch_creation_guard s msg w M Inputs) Tail)as Past.
destruct(finished_decl raised _ _ _ _ _ _ _ Past)as(v & last2 & Read2 & Next & Exit2).
destruct(proj1 Inputs)as(ptr & _ & Target & Rec).
assert(Value:v=ValWord ptr).
{ unfold recipient_load in Read2;cbn[eval]in Read2;rewrite(increment_eval s _ _ _ M)in Read2.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read2;lazymatch type of Read2 with context[classical_dec ?X]=>destruct(classical_dec X)in Read2 end;[|discriminate Read2].
change(memory s(msg+n2w 32)%w=panSem.Word ptr)in Rec;rewrite Rec in Read2;now injection Read2. }
subst v.
set(u:=set_var(strlit "recipient")(ValWord ptr)s)in *.
assert(Mu:has_word u(strlit "msg")msg)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
assert(Bind:reached root start (DecCall(strlit "vz")One(strlit "u256_is_zero")[dispatch_value_load](Seq(If live_guard live_arm Skip)recipient_code_site))u)by(eapply reached_child;[exact Decl|apply dec_run;[exact Read2|reflexivity]]).
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ (C:code u=guest_table) (no_dispatch_nonfee_error (strlit "u256_is_zero") eq_refl) Bind Next)as(vs & pc & ls & rt & vz & z & last3 & Args & Look & _ & Call & Post & End & Exit3).
assert(Cu:code u=guest_table)by exact C.
pose proof(system_dispatch_value_test u z msg pc ls rt vs vz Cu Mu Inputs Args ltac:(rewrite <-Cu;exact Look) Call)as ->.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu iszero_lookup Look)as ->.
pose proof(read_only_observation (fun x:state 64 F=>x)(fun _=>false)ltac:(intros f H;discriminate H)
(function_body guestFn_u256_is_zero)eq_refl (set_locals ls(dec_clock u)) z _ Cu Call)as Fr.
lazymatch type of End with evaluate(_,?post)=_=>exists post,last3,ptr end.
split;[eapply returning_zero_guard_reached_finished;[exact Post| |exact End];intros w V;unfold live_guard in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V|].
split;[exact Fr|split;[unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Target|]]].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mu|split;[rewrite Exit1;change(state_frame last=state_frame last3);rewrite Exit2;exact Exit3|]].
eapply returned_past_zero_finished;[|exact End];intros w V;unfold live_guard in V;cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;now injection V.
Qed.
End Qze8f.

Module Qze90.
Import Qzd62.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Theorem owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
message_tables_owning last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
assert(BaseBs:88<=w2n bs)by(exact(proj1(Bounds bs 80 (Cover _ _ (or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
apply(owned_message_region_frame en last bs pl rows n bo arr tx log builder msg fence first owns Cover hp next (n2w 88) (w2n bs-88) (n2w 88) (w2n bs+80-88) G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- apply N.le_refl.
- change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- intros a Low End Away;change(w2n(n2w 88:word 64))with 88 in Away;apply Old;lia.
Qed.
End Qze90.

Module Qze91.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qzd77.
Theorem owned_message_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(owned_mark_message_block_read en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(owned_message_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
End Qze91.

Module Qze92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qzd6b Qzdfe.
Import Qzd77.
Import Qzdfc Qz67b.
Definition message_external_word(msg a:word 64):=contained_word msg 176 a \/w2n heap_limit<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:
message_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->framed_table_word owns a /\w2n tx<=w2n a.
Proof.
intros(hp & old & fresh & warm & H & Al & Hi & Bf & Tf & Mf & Top & First & _) Reg [Cell|High].
- destruct Cell as(L & E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Theorem owned_message_code_return_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ret:
let buf:=block_key_address bs in mapped s ->message_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns /\forall a,message_external_word msg a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- split;[|intros;now rewrite(f_equal fst Data:memory t=memory s)].
exact(owned_message_same_data s t bs pl rows n bo arr tx log builder msg fence first owns Cover G Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(owned_message_same_data s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(owned_message_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0 (conj Lo Floor) Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(owned_mark_message_code_key_words u mid bs pl rows n bo arr tx log builder msg fence first owns Cover Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & Wm).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
2:{ intros a Cell;destruct(message_external_region s bs tx msg fence first owns a G (Cover _ _ (or_intror(conj eq_refl eq_refl))) Cell)as(Obs & Bound).
rewrite Mem,(Wm a Obs);change(memory z a=memory s a);rewrite(Around a)by(right;lia);exact(f_equal(fun p=>fst p a)Before). }
apply(owned_message_same_data mid t bs pl rows n bo arr tx log builder msg fence first owns Cover Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
Theorem owned_message_code_return {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ret:
let buf:=block_key_address bs in mapped s ->message_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns.
Proof. intros buf M G K L H R;exact(proj1(owned_message_code_return_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover ret M G K L H R)). Qed.
End Qze92.

Module Qze93.
Import Qz1a2.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qza12 Qz183 Qz992 Qz161 Qz7e Qz191 Qz68b Qz68d Qz993 Qz2a0 Qz995 Qz889 Qz50.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Lemma optional_mark_branches {F} root (start s t:state 64 F) target ret:
reached root start optional_tail s ->code s=guest_table ->has_word s(strlit "addr")target ->
evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s \/exists m z f v,has_word m(strlit "addr")target /\state_frame m=state_frame s /\evaluate(mark_read_call 8 "addr",m)=(None,z) /\reached root start (after_account_mark pre) z /\evaluate(after_account_mark pre,z)=(Some(panSem.Return v),f) /\state_frame t=state_frame f.
Proof.
intros At C K Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Final).
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid val C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Addr:has_word after(strlit "addr")target)by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn [evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:Test;try discriminate Tail.
destruct(negb _)eqn:Hit in Tail.
{ rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;rewrite Final;exact Frame. }
right.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Test,Hit;rewrite evaluate_eqn;reflexivity]. }
destruct(unary_forward_return root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db) Addr Tail)as(m & f & v & Pre & Key & E & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(z & Mark & Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qze93.

Module Qze94.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77.
Theorem owned_message_ext_code_return input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_memory _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(owned_mark_message_transaction mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & _).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:message_tables_owning result bs tx msg fence first owns).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_mark_message_transaction m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & _).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
pose proof(owned_message_block_lookup_return input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys (reached_trans _ _ _ _ _ _ Site Where) U P G3 Floor K3 Fit Query Read Time)as End.
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & _ & _ & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz9e5.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(owned_message_code_return lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Code)as End.
change(message_tables_owning(state_frame ef) bs tx msg fence first owns);rewrite Exit;exact End.
Qed.
End Qze94.

Module Qze95.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qz6ce Qzd8a Qzd8d Qz6de Qz984 Qz2e4.
Import Qze80.

Import asm.
Import Qzdd5 Qz60 Qz2a0.
Import panLang.
Import Qze83 Qz903 Qze81 Qz9b6.
Definition delegated_result_tail:=local_tail after_warming.
Example delegated_result_site:after_warming=DecCall(strlit "dcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "daddr")]delegated_result_tail.
Proof. reflexivity. Qed.
Example delegated_stores_checked:invariant_check dispatch_final_leaf (fun _=>false) delegated_result_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qze95.

Module Qze96.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qz52c Qze83 Qz6b0 Qz681 Qz5c9 Qz5c7 Qz2a0 Qzda Qz152.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd77 Qzded Qzd6b Qz5c4 Qz9f7 Qz889 Qz66d Qz67b.
Import Qzde8 Qze84 Qze5.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(fee_for fee,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(returning_local_call s t None _ _ Charge)as(pc & l & sh & rv & done_ & (vals & _ & L & _) & Call & Fr & Names).
assert(Fee:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(charge_gas_frame (set_locals l(dec_clock s))done_ child rv Ev Call)as(G & Word).
split;[exact Names|split;[change(globals(state_frame t)=globals s);now rewrite Fr|intros a A B;change(memory(state_frame t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Lemma paid_message_tables {F}(s t:state 64 F)child fee bs tx msg fence first owns tab:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
evaluate(fee_for fee,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\locals t=locals s /\globals t=globals s /\leaf_table_slot t child 168 tab /\gas_cell t msg 152=Word tab.
Proof.
intros M Fr Ev (D & Cell) Slot G E;destruct(returning_delegation_fee s t child fee M Ev E)as(Names & Gl & W).
pose proof G as(hp & old & fresh & warm & H & Al & Hi & L1 & L2 & L3 & L4 & L5 & _).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
pose proof(proj1 Fr)as Floor;change(w2n hp<=scratchStart)in Hi.
assert(Prefix:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split.
- refine(owned_message_tables_frame s t bs tx msg fence first owns hp hp G H _ Al (conj (N.le_refl _) Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte Prefix).
unfold heap_ptr_at;rewrite Gl;exact H.
- split;[exact Names|split;[exact Gl|split]].
+ split;[now rewrite Dom|unfold gas_cell;rewrite W;[exact Cell| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia].
+ unfold gas_cell;rewrite Prefix;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qze96.

Module Qze97.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz9fd Qz9fc Qz9f7 Qz1 Qz162 Qz4b Qz680 Qz67b Qz66d Qz5c5 Qz186 Qz1d Qz17 Qz5 Qz3 Qz7e Qz19d Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma instance_setter_observes_segment {F}(s t:state 64 F) hp item key value ret base len:
instance_ready s hp item ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->
(forall b bytes,instance_segments item b bytes ->segment_apart base len b bytes) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,contained_word base len a ->memory t a=memory s a.
Proof.
intros (Floor & Width & Stride & Content) M H Limit T K V Lo Size Hi Apart Run.
pose proof(table_contents_segments _ _ _ _ _ _ Content Floor Stride
(table_address item) 88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Table).
destruct Content as(Min & _ & _ & _ & _ & Shape).
assert(Cap:2<=array_capacity(table_arrays_at item))by(unfold array_capacity;nia).
assert(Outside:table_outside_segment base len (table_address item)(array_keys(table_arrays_at item))
(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))
(array_capacity(table_arrays_at item))(table_stride item)).
{ unfold table_outside_segment;repeat split;apply Apart;unfold instance_segments,array_segments,table_segment;auto 8. }
destruct Shape as[(Layout & Header & Empty)|(pos & next & Route & Range & Twice)].
- refine(setter_segment_frame s t (table_address item) _ _ _ (n2w 0)
(table_bytes item)(table_stride item) _ (n2w 1) hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
left;split;[exact Empty|split;[exact Header|split;[|split;[|exact Layout]]]];change (w2n (n2w 0:word 64)) with 0 || change (w2n (n2w 1:word 64)) with 1;lia.
- refine(setter_segment_frame s t (table_address item) _ _ _ pos
(table_bytes item)(table_stride item) _ next hp key value ret base len
M H Table Limit Cap T K V _ Lo Size Hi Outside Run).
right;split;[exact Width|split;[exact Route|lia]].
Qed.
End Qze97.

Module Qze98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze97 Qze84 Qzd77 Qzd6b Qz9fd Qz889 Qzd66 Qzc30 Qzd65 Qz9f7 Qz680 Qz186 Qz5c5 Qz5bb Qz67b Qz162 Qz4b Qz183 Qze83 Qz50 Qz1 Qzdb Qz5 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate.

Theorem warm_message_observes_segment {F}(s t:state 64 F) child tab key bs tx msg fence first owns hp base len:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
88<=w2n base ->24<=len ->w2n base+len<=w2n tab ->
evaluate(delegated_warm,s)=(None,t) ->
forall a,contained_word base len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G H Low Length Below Run.
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
destruct G as(h & old & fresh & warm & Ptr & A & Limit & Bs & Tx & Msg & Top & End
& Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & item & post & Found & Row).
pose proof Row as((_ & Field) & Width & Stride).
change(gas_cell s msg 152=Word(table_address item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item ((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:instance_ready setter hp item).
{ change(instance_ready(state_frame setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(state_frame setter));rewrite Input;exact M. }
assert(P:heap_ptr_at setter hp).
{ change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact H. }
assert(LowTable:w2n tab+88<=w2n hp /\forall b len,instance_segments item b len ->w2n tab<=w2n b).
{ pose proof Ready as(B & W & S & Content).
pose proof(table_contents_segments _ _ _ _ _ _ Content B S (table_address item) 88
(or_introl(conj eq_refl eq_refl)))as(_ & _ & EndTab).
rewrite Addr;split;[exact EndTab|].
destruct Content as(_ & _ & _ & _ & _ & Shape).
assert(HasLayout:exists pos,insertion_table_layout s (table_address item)
(array_keys(table_arrays_at item))(array_nodes(table_arrays_at item))(array_order(table_arrays_at item))
pos(table_bytes item)(table_stride item)(array_capacity(table_arrays_at item))).
{ destruct Shape as[(Lay & _)|(pos & next & ((Lay & _) & _) & _)];eauto. }
destruct HasLayout as(pos & (B0 & N0 & O0) & K0 & K1 & _).
intros b width [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
assert(Away:forall b bytes,instance_segments item b bytes ->segment_apart base len b bytes).
{ intros b bytes Seg;left;pose proof(proj2 LowTable b bytes Seg);lia. }
intros a Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Output,<-Input.
exact(instance_setter_observes_segment setter last hp item key (n2w 1) rv base len R Ms P Limit
ltac:(now rewrite <-Addr) Key V Low Length ltac:(pose proof(proj1 LowTable);lia) Away SetRun a Cell).
Qed.
End Qze98.

Module Qze99.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qz52c Qze83 Qz6b0 Qz681 Qz5c9 Qz5c7 Qz2a0 Qzda Qz152.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd77 Qzded Qzd6b Qz5c4 Qz9f7 Qz889 Qz66d Qz67b.
Import Qzde8 Qze84 Qze5.
Import Qze96 Qze82 Qze83.
Import Qze98 Qz49.
Theorem finished_warming_tables_observer {F}(copied last:state 64 F)child tab key bs tx msg fence first owns (before after:state 64 F->Prop):
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
(forall s,memory s=memory copied ->globals s=globals copied ->memaddrs s=memaddrs copied ->be s=be copied ->before s) ->
(forall s t fee,mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
message_tables_owning s bs tx msg fence first owns ->evaluate(fee_for fee,s)=(None,t) ->before s ->before t) ->
(forall s t,mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->before s ->after t) ->
(forall s,before s ->after s) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
after warmed.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query KeepRead KeepFee KeepWarm Done Run;pose proof(reached_root dispatch_copy_rest copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ (proj1 M) Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
assert(Km:has_word mid(strlit "daddr")key)by(unfold mid,restored_bindings,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:leaf_table_slot mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold gas_cell;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:gas_cell mid msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:message_tables_owning mid bs tx msg fence first owns).
{ refine(owned_message_tables_frame copied mid bs tx msg fence first owns h h G Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- intros;now rewrite Mem. }
assert(Before:before mid)by(exact(KeepRead mid Mem Gl Dom Byte)).
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(seq_done _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(paid_message_tables mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold has_word;rewrite Nm;exact Km|split;[exact Gw|]].
exact(Done warmed (KeepFee mid warmed 100 Mm Em Gm Branch Before)).
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(paid_message_tables mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_message_table paid warmed child tab key bs tx msg fence first owns (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & _).
split;[unfold has_word;rewrite Nw;exact Kp|split;[exact Gw|]].
assert(Mp:mapped paid)by(exact(mapped_preserved _ _ _ _ Fee Mm)).
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
exact(KeepWarm paid warmed Mp Kp Ep Sp Vp Gp Warm (KeepFee mid paid 3000 Mm Em Gm Fee Before)).
Qed.

Theorem finished_warming_tables_with_frame {F}(copied last:state 64 F)child tab key bs tx msg fence first owns (observe:word 64->N->Prop):
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
(forall b len,observe b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n tab /\w2n b+len<=scratchStart) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
forall b len a,observe b len ->contained_word b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Ranges Run.
set(P:=fun s:state 64 F=>forall b len a,observe b len ->contained_word b len a ->memory s a=memory copied a).
assert(FeeKeep:forall (u v:state 64 F) fee, mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(fee_for fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & _ & Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(finished_warming_tables_observer copied last child tab key bs tx msg fence first owns P P
M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ (fun _ H=>H) Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_ & _ & _ & Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
specialize(Ranges b len Seen)as(L & Size & Below & Limit).
pose proof Gu as(hp & os & fs & ws & Ptr & _).
rewrite(warm_message_observes_segment u v child tab key bs tx msg fence first owns hp b len
Mu Ku Eu Su Vu Gu Ptr L Size Below Heat a Cell);exact(Before b len a Seen Cell).
Qed.

Theorem finished_warming_tables {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
destruct(finished_warming_tables_with_frame copied last child tab key bs tx msg fence first owns
(fun _ _=>False) M Fr K Ev Slot Msg G Bs Tx Reg Fit Query ltac:(intros;contradiction) Run)
as(warmed & fin & At & End & Frame & Name & Tables & _).
exists warmed,fin;exact(conj At(conj End(conj Frame(conj Name Tables)))).
Qed.
End Qze99.

Module Qze9a.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze85 Qze87 Qze79 Qze7e Qz482 Qze86 Qzd68 Qzd77.
Import Qze88 Qze7a Qzdd5 Qz2a0 Qz60.
Definition delegation_exit {F}(gate after end_arm:state 64 F)(raised:bool)(rv:v 64):Prop:=
if raised then end_arm=after else reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),after).
Lemma finished_delegation_choice {F}(gate after:state 64 F) raised rv:
code gate=guest_table ->evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,after) ->
(raised=false /\delegation_exit gate after gate false rv) \/
exists end_arm,reached delegation_guard_tail gate delegation_arm gate /\evaluate(delegation_arm,gate)=(delegation_outcome(if raised then Some rv else None),end_arm) /\delegation_exit gate after end_arm raised rv.
Proof.
intros C Run;pose proof(reached_root delegation_guard_tail gate)as At.
destruct raised.
- destruct(raised_delegation_choice _ _ _ _ rv At C Run)as(Site & E);right;exists after;exact(conj Site(conj E eq_refl)).
- rewrite delegation_tail_shape in Run,At.
destruct(returning_sequence (If delegation_test delegation_arm panLang.Skip) after_delegation_test gate after rv eq_refl Run)as(u & Test & End).
assert(Next:reached delegation_guard_tail gate after_delegation_test u)by(eapply reached_child;[exact At|apply seq_right_run;exact Test]).
destruct(if_or_skip _ _ _ _ Test)as[(w & Val & Nz & Body)| ->];[right|left;exact(conj eq_refl(conj Next End))].
exists u;split;[|exact(conj Body(conj Next End))];eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
pose proof(branch_run delegation_test delegation_arm Skip gate w Val)as Edge;destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Edge].
Qed.
Theorem finished_delegated_buffer {F}(gate after:state 64 F) raised rv bs tx msg fence first owns:
mapped gate ->message_tables_owning gate bs tx msg fence first owns ->evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,after) ->
(raised=false /\delegation_exit gate after gate false rv) \/
exists end_arm hp stop copied last,reached delegation_guard_tail gate dispatch_copy_rest copied /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")hp /\(aligned 3 hp /\w2n hp+24<=w2n stop /\delegation_copy_observation gate copied hp stop) /\
message_tables_owning copied bs tx msg fence first(add_interval owns hp stop) /\delegation_exit gate after end_arm raised rv.
Proof.
intros M G Run;destruct(finished_delegation_choice gate after raised rv (proj1 M) Run)as[Skip|(end_arm & At & Arm & Exit)];[now left|right].
destruct(delegated_buffer_tables gate end_arm (if raised then Some rv else None) bs tx msg fence first owns M G Arm)
as(hp & stop & copied & last & Site & Tail & Frames & Key & Fit & Group).
exists end_arm,hp,stop,copied,last;exact(conj(reached_trans _ _ _ _ _ _ At Site)(conj Tail(conj Frames(conj Key(conj Fit(conj Group Exit)))))).
Qed.
End Qze9a.

Module Qze9b.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qze83 Qz46d Qz48e Qz95f Qz484 Qze7e Qz481 Qze79.
Import Qze86.
Import Qz47e.
Lemma unary_exception_data {F}(s t:state 64 F)f name arg w body tag err:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(unary_statement f arg,s)=(Some(Exception tag err),t) ->
exists last,evaluate(body,unary_entry s name w)=(Some(Exception tag err),last) /\memory_globals t=memory_globals last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[unary_statement evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_ && _)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;[destruct r|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- injection E as -> -> <-;exists last;split;reflexivity.
Qed.
Lemma failed_delegation_fee_data {F}(s t:state 64 F)n err:code s=guest_table ->
evaluate(fee_for n,s)=(Some(Exception(strlit "EvmErr")err),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(rewrite C;exact(gas_fee_lookup false)).
destruct(unary_exception_data s t (strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(function_body guestFn_charge_gas) _ err Fn eq_refl E)as(z & Call & ->).
exact(charge_exception_unchanged (unary_entry s (strlit "amount")(n2w n)) z _ _ C Call).
Qed.
Lemma raised_delegated_access_data {F}(copied last:state 64 F)err:
code copied=guest_table ->evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")err),last) ->
memory_globals last=memory_globals copied.
Proof.
intros C Run;rewrite(proj1 cold_access_shape)in Run.
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ C (no_dispatch_nonfee_error (strlit "is_warm_address") eq_refl) (reached_root _ copied) Run)as(vs & b & ls & rt & v & z & fin & Args & Look & _ & Test & _ & Tail & Exit).
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Cm:code mid=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(raise_before_suffix _ _ mid fin err Cm (clean_dispatch_statement after_warming eq_refl) Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Same:memory_globals fin=memory_globals mid).
{ destruct(negb _)in Branch;[apply(failed_delegation_fee_data mid fin 100 err Cm Branch)|].
apply(failed_delegation_fee_data mid fin 3000 err Cm);apply(raise_before_suffix _ _ mid fin err Cm (clean_dispatch_statement delegated_warm eq_refl) Branch). }
change(memory_globals(state_frame last)=memory_globals copied);rewrite Exit;change(memory_globals fin=memory_globals copied);rewrite Same;exact Data.
Qed.
End Qze9b.

Module Qze9c.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze85 Qze87 Qze79 Qze7e Qz482 Qze86 Qzd68 Qzd77.
Import Qze88 Qze7a Qzdd5 Qz2a0 Qz60.
Import Qze9a Qzde8 Qze9b.
Lemma narrow_message_tables {F}(s:state 64 F) bs tx msg fence first (big small:word 64->N->Prop):
(forall b n,small b n ->big b n) ->message_tables_owning s bs tx msg fence first big ->message_tables_owning s bs tx msg fence first small.
Proof.
intros Sub (hp & old & fresh & warm & H & Al & Hi & L1 & L2 & L3 & L4 & L5 & Bs & Ts & B & T & W & (G & Pair) & Unique & Bounds).
exists hp,old,fresh,warm;repeat first[split;[assumption|]|assumption].
split.
- split;[|exact Pair];intros r I;destruct(G r I)as(Ready & Apart);split;[exact Ready|intros b n c k Sg Seg;exact(Apart _ _ _ _ (Sub _ _ Sg) Seg)].
- split;[exact Unique|intros b n O;exact(Bounds b n (Sub _ _ O))].
Qed.
Theorem raised_delegation_tables {F}(gate after:state 64 F)rv bs tx msg fence first owns:
mapped gate ->message_tables_owning gate bs tx msg fence first owns ->evaluate(delegation_guard_tail,gate)=(Some(Exception(strlit "EvmErr")rv),after) ->
message_tables_owning after bs tx msg fence first owns.
Proof.
intros M G Run.
destruct(finished_delegated_buffer gate after true rv bs tx msg fence first owns M G Run)
as[(Bad & _)|(end_arm & hp & stop & copied & last & Site & Tail & Exit & Key & Room & Group & Same)];[discriminate|].
change(end_arm=after)in Same;subst end_arm.
pose proof(raised_delegated_access_data copied last rv (proj1(path_mapped _ _ _ _ M Site)) Tail)as Data.
pose proof(f_equal snd Data:globals last=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof Group as(h & old & fresh & warm & Ptr & Al & Hi & _).
assert(Fin:message_tables_owning last bs tx msg fence first(add_interval owns hp stop)).
{ refine(owned_message_tables_frame copied last bs tx msg fence first _ h h Group Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory last=memory copied). }
change(message_tables_owning(state_frame after)bs tx msg fence first owns);rewrite Exit.
exact(narrow_message_tables last bs tx msg fence first _ owns (fun b n O=>or_introl O) Fin).
Qed.
End Qze9c.

Module Qze9d.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Import Qzd6b.
Import Qzd77 Qz67b.
Lemma message_fields_frame {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) hp stop offsets:
(forall i,List.In i offsets ->i<=168 /\i<>152 /\i<>160) ->
owns fence (w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off offsets ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros Fields Region (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i offsets ->i<=168)by(intros i I;exact(proj1(Fields i I))).
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a L;apply Keep;[lia|intros i J Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);lia]. }
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* assert(Move:forall row item,List.In row message_access_rows ->represents_block_row s msg row item ->represents_block_row t msg row item).
{ intros row item [<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold gas_cell;rewrite Keep;try exact Word.
all: cbn[record_offset];try(rewrite Off by lia;lia);intros i J Eq;apply(f_equal w2n)in Eq;specialize(Fields i J);rewrite !Off in Eq by lia;lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]].
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1 Gr r I)as(Ready & Apart);pose proof(instance_span s hp r b len Ready Seg)as(_ & Bound).
apply Keep;[lia|intros i J Eq;specialize(Apart fence (w2n first-w2n fence) b len Region Seg);unfold segment_apart in Apart;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i J);pose proof(Range i J);lia].
Qed.
Lemma message_output_fields_frame {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) hp stop:
owns fence (w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof. apply(message_fields_frame s t bs tx msg fence first owns hp stop [104;112;120;168]);intros i [<-|[<-|[<-|[<-|[]]]]];lia. Qed.
End Qze9d.

Module Qze9e.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qz6ce Qzd8a Qzd8d Qz6de Qz984 Qz2e4.
Import Qze80.

Import asm.
Import Qzdd5 Qz60 Qz2a0.
Import panLang.
Import Qze83 Qz903 Qze81 Qz9b6.
Import Qze95 Qze9d Qz162 Qzd77 Qz4b Qz2a5 Qz2ff Qze69 Qze8d Qze5.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
preserves_phrase dispatch_body en (tracked_word addr initial) delegated_result_tail.
Proof.
intros M Ev Cells V Away Below.
refine(invariant_check_sound _ _ _ (tracked_word_frame addr initial) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ (proj1 M) _ _ Visit) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)delegated_result_tail)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegated_result_tables {F}(en s t:state 64 F)child bs tx msg fence first owns:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_result_tail,s)=(None,t) ->message_tables_owning t bs tx msg fence first owns.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 0) delegated_result_tail Checks s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_output_fields_frame s t bs tx msg fence first owns hp hp Reg G Ptr _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a (memory s a) M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End Qze9e.

Module Qze9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f.
Definition bitmap_observer(p:prog 64):=match p with panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "compute_jumpdests")|_=>false end.
Example bitmap_no_arena_writer:forallb(excluded_entry bitmap_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example bitmap_no_initializer:forallb(excluded_entry bitmap_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_bitmap_arenas {F}(start s:state 64 F)p args lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->calls_here p(strlit "compute_jumpdests")args ->
reached Qz1d.entry_call start p s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P Site At Time;apply(paired_source_arena bitmap_observer start s p lower bitmap_no_arena_writer bitmap_no_initializer);try assumption.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
- destruct p;cbn[calls_here]in Site;try contradiction;destruct Site as[-> _];reflexivity.
Qed.
End Qze9f.

Module Qzea0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qz6ce Qzd8a Qzd8d Qz6de Qz984 Qz2e4.
Import Qze80.

Import asm.
Import Qzdd5 Qz60 Qz2a0.
Import panLang.
Import Qze83 Qz903 Qze81 Qz9b6.
Import Qze95 Qze9d Qz162 Qzd77 Qz4b Qz2a5 Qz2ff Qze69 Qze8d Qze5.
Import Qze9f Qz6cf Qz4ff Qz484 Qz60f Qz17 Qz63 Qz2ac Qz6de Qz9ff.
Import Qze9e.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start after_delegation_test s ->lower<=clock(snd(evaluate(after_delegation_test,s))) ->
w2n addr<scratchStart ->forall initial site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation after_delegation_test s (tracked_word addr initial) site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_return_time _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(initialized_bitmap_arenas start u site args lower M B U P Here Site ltac:(lia))as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mu)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock u)) t x (proj1 Mu) Run). }
destruct(bitmap_call_length u t args b ls rt v Mu Enter Run)as(len & -> & Len & Fit).
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock u)) t len fp sp v (proj1 Mu) Len Fit Fp Sp Order Run)
as(bm & _ & Lo & _ & _ & Keep);unfold tracked_word in *;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)after_delegation_test)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finished_dispatch_tables {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->message_tables_owning t bs tx msg fence first owns.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 6) after_delegation_test Checks s t _ (path_code _ _ (proj1 Me) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_output_fields_frame s t bs tx msg fence first owns hp hp Reg G Ptr _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I).
Qed.
End Qzea0.

Module Qzea1.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77 Qzd68 Qze94 Qze83 Qze95 Qz903 Qzded Qze99 Qze88.
Lemma allocated_message_query(key stop:word 64)(owns:word 64->N->Prop):
aligned 3 key ->w2n key+24<=w2n stop ->
forall a,query_words key 20 a ->exists b len,add_interval owns key stop b len /\contained_word b len a.
Proof.
intros Al Fit a (j & J & ->);exists key,(w2n stop-w2n key);split;[right;auto|].
unfold contained_word;rewrite(query_cell_address key 20 j ltac:(pose proof(w2n_lt stop);lia) J).
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al;pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem delegated_message_code input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_warming warmed ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(owned_message_ext_code_return input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) D Sys (reached_trans _ _ _ _ _ _ At Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
End Qzea1.

Module Qzea2.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77 Qzd68 Qze94 Qze83 Qze95 Qz903 Qzded Qze88.
Import Qz4c6 Qzdd2 Qz46 Qz2e4 Qze89 Qze9a Qze9c Qze9e Qzea0 Qze99 Qzea1 Qz4ab Qze5 Qze7a Qze81 Qzdd5.
Theorem delegation_guard_tables input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
(raised=false ->message_warm_handle gate child msg) ->evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) ->
active_message_tables ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(raised_delegation_tables gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->message_tables_owning u bs tx msg fence first base ->message_tables_owning ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(finished_dispatch_tables start en u ended lower child bs tx msg fence first base rv M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- apply(Finish gate (reached_trans _ _ _ _ _ _ At Visit) End G).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
apply(Finish end_arm (reached_trans _ _ _ _ _ _ At Next) End).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G (Handle eq_refl) Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_tables copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Entry Site) U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz).
pose proof(delegated_result_tables en post z child bs tx msg fence first owns Me Ev Cells Fr Link (reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg) Gz Done)as Good.
change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(narrow_message_tables z bs tx msg fence first owns base (fun b l O=>or_introl O) Good).
Qed.
End Qzea2.

Module Qzea3.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc.
Import Qz6cd Qz973 Qz972 Qz974 Qz97f Qz19b Qz1c8 Qz97b Qz97e Qz983 Qz6de Qz97c.
Import Qz9e3 Qzd19 Qzd0d Qz9b7 Qz6cb Qz39b.
Theorem dispatch_witness_mark_cell input ctxt s0 k en st last rv nib addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start dispatch_body en ->reached dispatch_body en after_block_read st ->
scratchStart<=w2n addr ->dispatch_order en addr ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Order Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Sub))as C.
apply(witness_word_kept st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(reached_trans _ _ _ _ _ _ Sub At)as Visit.
+ refine(dispatch_hash_invocation_frame start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
destruct(Order _ _ Visit (observe_call _ _ _ Here (or_intror eq_refl)))as[(lo & hi & _ & Sp & Bound)(hp & fp & sp & Ptr & Ordered)].
assert(Arenas:decoder_entry_room(set_locals ls(dec_clock u))addr).
{ destruct(proj2 Ptr)as(_ & S);change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))in S.
rewrite S in Sp;injection Sp as <-;exists hp,fp,sp;exact(conj Ptr(conj Ordered(proj2 Bound))). }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=guest_table) by exact(path_code _ _ (proj1 M) _ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(initialized_decoder_field_width start u field_state site xs _ ls rt i e val (proj1 M)
(installed_root_constants input ctxt s0 k D) All Here Enter Seen Read). }
unfold tracked_word in *;rewrite(decoder_entry_frame start u t site xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member (proj1 witness_nibble_key) _ _ _ _ C (proj2 witness_nibble_key) At))as G.
apply(witness_nibble_frame st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qzea3.

Module Qzea4.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz891 Qz8c3 Qz78e Qz400 Qz436 Qz890 Qz5dc Qz43b Qz31b Qz319 Qz31f Qz50 Qz2f5 Qz2f4 Qz431 Qz7e Qz19d Qz1d Qza Qz1a2 Qz43a Qz7 Qz435 Qz5 Qz3 Qz434 Qz432 Qz72 Qz5f Qz433 Qz162 Qz4b Qz17 Qz40a Qz9e3 Qzaea Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Example cache_init_workspace_checks:
forallb(excluded_entry state_init_mark before_database_calls)(functions guestAst)=true /\
forallb(excluded_entry state_init_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma before_cache_init {F} a b(s u:state 64 F)p:
code s=guest_table ->state_init_mark(Seq a b)=false ->
excludes_site state_init_mark before_database_calls a=true ->state_init_mark p=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path.
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 cache_init_workspace_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.

Theorem state_init_cache_workspace_order_with_startup_nibble {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start (function_body guestFn_state_init)u ->
exists ws,heap_ptr_at u ws /\w2n sponge_frontier<=w2n ws /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n ws /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n nib+64<=w2n digits)).
Proof.
intros M Base Visit;pose proof state_init_signature as Mark.
destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))
entry (function_body guestFn_state_init) u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(before_cache_init first_initializer _ entry u _ (proj1 M0) eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0)as Ma.
pose proof(first_initializer_arenas entry a M0 Base Mem)as Aa.
destruct(before_cache_init sha_start _ a u _ (proj1 Ma) eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(before_cache_init sponge_start _ b u _ (proj1 Mb) eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb)as Mc.
assert(SpongeTail:reached after_sponge_startup c (function_body guestFn_state_init)u)by exact T3.
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge)as Floor.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
assert(NoInit:forall p s args,reached after_sponge_startup c p s ->calls_here p(strlit "mem_init")args ->False).
{ intros p s args Site Here;pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Mc) Early Site)as No.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier)(proj1 Mc) NoInit
state_init_mark (proj2 cache_init_workspace_checks) Marks Pure Floor _ u SpongeTail Mark)as(ws & W & WLo & Wh).
destruct(before_cache_init mpt_ssz_start _ c u _ (proj1 Mc) eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(mapped_preserved _ _ _ _ Ssz Mc)as Md.
destruct(before_cache_init mpt_start _ d u _ (proj1 Md) eq_refl eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall p(x y:state 64 F),arena_check checkpoint_env p=true ->
mapped x ->guest_arenas x ->evaluate(p,x)=(None,y) ->guest_arenas y).
{ intros p x y Safe Map A Run;exact(arena_check_sound _ checkpoint_env_sound p Safe x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha)as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac Ssz)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt)as(out & _ & Stable).
destruct(Stable state_init_mark (proj2 cache_init_workspace_checks) _ u T5 Mark)as(Val & q & Q & Bound & Max).
change(heap_ptr_at u q)in Q;unfold heap_ptr_at in Q,W;rewrite W in Q;injection Q as <-.
assert(Startup:startup_mpt_state start=e).
{ unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];
rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;reflexivity. }
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
assert(Nibble:exists nib,FLOOKUP(globals e)nibble_key=Some(ValWord nib) /\allocated_through(w2n nib+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))
by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Run). }
destruct mpt_scratch_checks as(_ & _ & Excluded & Clean & Checked & NoHeapWrites).
exists ws;split;[exact W|split;[exact WLo|split]].
- intros key Name;rewrite Startup in Name.
destruct mpt_index_checks as(Keep & Safe & _).
pose proof(proj2(reached_keeps_key _ _ Keep _ _ _ _ (proj1 Me) Safe T5))as Same.
rewrite Same,Name in Val;injection Val as <-;exact Bound.
- destruct Nibble as(nib & Binding & NibFloor).
destruct nibble_key_checked as(NibClosed & After & _).
exists nib;split;[now rewrite Startup|split].
{ rewrite(proj2(reached_keeps_key _ _ NibClosed _ _ _ _ (proj1 Me) After T5));exact Binding. }
split.
+ assert(NoMemInit:forall p s args,reached after_mpt_startup e p s ->calls_here p(strlit "mem_init")args ->False).
{ intros p s args At Call.
pose proof(excluded_reach _ _ Excluded _ _ _ _ (proj1 Me) Clean At)as No.
destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate No. }
destruct(runtime_heap_floor after_mpt_startup e(w2n nib+64)(proj1 Me) NoMemInit
state_init_mark (proj2 cache_init_workspace_checks) Checked NoHeapWrites NibFloor _ u T5 Mark)
as(last & Here & Lo & _).
change(heap_ptr_at u last)in Here;unfold heap_ptr_at in Here;rewrite W in Here;injection Here as <-;exact Lo.
+ intros digits H.
rewrite Startup in H;unfold heap_ptr_at in H.
destruct NibFloor as(front & NibHeap & NibSpace & _).
rewrite H in NibHeap;injection NibHeap as <-;exact NibSpace.
Qed.

Theorem state_init_cache_workspace_order_with_nibble {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start (function_body guestFn_state_init)u ->
exists ws,heap_ptr_at u ws /\w2n sponge_frontier<=w2n ws /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n ws).
Proof.
intros M Base Visit;destruct(state_init_cache_workspace_order_with_startup_nibble start u M Base Visit)
as(ws & Heap & Sponge & Key & nib & Nib & Local & Space & Earlier).
exists ws;split;[exact Heap|split;[exact Sponge|split;[exact Key|]]].
exists nib;exact(conj Nib(conj Local Space)).
Qed.
End Qzea4.

Module Qzea5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzea4 Qz9e3 Qzaea Qz890 Qz891 Qz99b Qz99a Qz9e2 Qz9b3 Qz5f2 Qz17 Qz1d Qz19d Qz7e Qz5 Qz3 Qz22 Qz437 Qz2f5 Qz9e4 Qz9b4 Qz8c Qz1a2 Qz50 Qz1a3 Qz2f4 Qz46b Qz46c Qz7.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example state_init_keeps_nibble_pointer:
keeps_key nibble_key after_mpt_calls(function_body guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_attempt_nibble_origin input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->
FLOOKUP(globals st)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Site.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>discard "state_init" state_setup_args)by(vm_compute;discriminate);exfalso;apply N;exact Bad. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some(
[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))
by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Returned). }
destruct(state_init_cache_workspace_order_with_nibble start _ M (declaration_base _ _ _ D) At)
as(_ & _ & _ & _ & (nib & Startup & Binding & _)).
change(FLOOKUP(globals last)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
pose proof(run_keeps_key _ _ (proj1 nibble_key_checked) (function_body guestFn_state_init,set_locals ls(dec_clock pre))
C state_init_keeps_nibble_pointer _ _ Run)as Keep.
exact(eq_trans Keep(eq_trans Binding(eq_sym Startup))).
Qed.

Theorem initialized_system_nibble_origin input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Root Later.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Visit).
Qed.
End Qzea5.

Module Qzea6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzc66 Qz891 Qz436 Qzc31 Qz9fd Qzc2d Qz162 Qz9e3.

Open Scope N_scope.

Definition registered_witness_layout {F}(start s:state 64 F) ws lo hi:Prop:=
w2n sponge_frontier<=hi /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=hi) /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=hi) /\
(forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=hi) /\
(forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=hi) /\
exists tab arr count,memory s ws=panSem.Word tab /\w2n arr+16*count<=w2n ws /\
protected_registered_database s ws tab arr hi count lo hi.

Theorem registered_witness_layout_frame {F}(start s t:state 64 F) ws lo hi:
registered_witness_layout start s ws lo hi ->
memaddrs t=memaddrs s ->be t=be s ->memory t ws=memory s ws ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory t a=memory s a) ->
registered_witness_layout start t ws lo hi.
Proof.
intros(Sp & Key & Digits & Nibbles & Hash & tab & arr & count & Pointer & Extent & Registry) Dom Byte Saved Words.
split;[exact Sp|split;[exact Key|split;[exact Digits|split;[exact Nibbles|split;[exact Hash|]]]]].
exists tab,arr,count;split;[now rewrite Saved|split;[exact Extent|]].
exact(protected_registered_database_frame s t ws tab arr hi count lo hi Registry Dom Byte Words).
Qed.

Lemma witness_cache_record_before_heap {F}(s:state 64 F) hp ws item:
witness_storage_cache s hp ws item ->w2n ws+8<=w2n hp.
Proof.
intros(_ & _ & _ & Earlier & Ready).
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header));lia.
Qed.
End Qzea6.

Module Qzea7.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzea5 Qz891 Qz9e3 Qz9b7 Qzd0d Qzd19 Qz40a Qz60f Qz31c Qz1d Qz19d Qz7e Qz5 Qz3 Qz162 Qz4b Qz436 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Definition older_witness_word {F}(start:state 64 F) (ceiling a:word 64):=
w2n sponge_frontier<=w2n a /\ w2n a+8<=w2n ceiling /\
exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n a.

Lemma older_witness_word_min {F}(start:state 64 F)ceiling a:
older_witness_word start ceiling a ->88<=w2n a.
Proof.
intros(Sponge & _);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.

Theorem returning_witness_keeps_older_word input ctxt s0 k sys en last lower base ceiling a ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n ceiling<=w2n base ->
older_witness_word start ceiling a ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
memory last a=memory en a.
Proof.
intros D start Sys Visit Prior Saved H Max Fit (Sponge & Low & (nib & Startup & Room)) Run Cut.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(path_code _ _ C _ _ At)as Ce.
assert(Ptr:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(initialized_system_nibble_origin input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
apply(witness_word_kept en last a ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib a lower ret
D At H Max ltac:(lia) Ptr Room Sponge Prior Saved Run Cut).
Qed.

Import Qz50 Qzea6.

Definition witness_older_frame {F}(start s t:state 64 F) ceiling:Prop:=
memaddrs t=memaddrs s /\be t=be s /\
forall a,older_witness_word start ceiling a ->memory t a=memory s a.

Lemma witness_older_frame_trans {F}(start s t u:state 64 F) ceiling:
witness_older_frame start s t ceiling ->witness_older_frame start t u ceiling ->
witness_older_frame start s u ceiling.
Proof.
intros(D1 & B1 & W1)(D2 & B2 & W2);split;[now rewrite D2|split;[now rewrite B2|]].
intros a Guard;now rewrite W2,W1 by exact Guard.
Qed.

Lemma witness_older_frame_state {F}(start s t:state 64 F) ceiling:
state_frame t=state_frame s ->witness_older_frame start s t ceiling.
Proof.
intros E;split;[exact(f_equal (@memaddrs _ _)E)|split;[exact(f_equal (@be _ _)E)|]].
intros a _;exact(f_equal(fun x=>memory x a)E).
Qed.

Lemma witness_older_frame_words {F}(start s t:state 64 F) ceiling:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n ceiling ->memory t a=memory s a) ->
witness_older_frame start s t ceiling.
Proof.
intros Dom Byte Words;split;[exact Dom|split;[exact Byte|]].
intros a Guard;exact(Words a (older_witness_word_min start ceiling a Guard)(proj1(proj2 Guard))).
Qed.

Theorem witness_older_frame_preserves_layout {F}(start s t:state 64 F) ceiling ws lo hi:
witness_older_frame start s t ceiling ->registered_witness_layout start s ws lo hi ->
w2n ws+8<=w2n ceiling ->hi<=w2n ws ->
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib)) ->
registered_witness_layout start t ws lo hi.
Proof.
intros(Dom & Byte & Words)Layout Space Upper(nib & Binding).
pose proof Layout as(Sponge & _ & _ & Nibble & _).
pose proof(Nibble nib Binding)as Room.
refine(registered_witness_layout_frame start s t ws lo hi Layout Dom Byte _ _).
- apply Words;split;[lia|split;[exact Space|exists nib;split;[exact Binding|lia]]].
- intros a Above Below;apply Words;split;[lia|split;[lia|exists nib;split;[exact Binding|lia]]].
Qed.
End Qzea7.

Module Qzea8.
Import Qzd62.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qzd77.
Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6 Qz67b.
Definition dispatch_recipient_word {F}(en:state 64 F)(msg a:word 64):=contained_word msg 176 a \/(scratchStart<=w2n a /\dispatch_order en a).
Lemma forget_recipient_order {F}(en:state 64 F)msg a:dispatch_recipient_word en msg a ->message_external_word msg a.
Proof. intros[O|(H & _)];[now left|now right]. Qed.
Lemma dispatch_witness_table_word input ctxt s0 k sys dispatch en last lower bs tx msg fence first owns rv a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_block_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->dispatch_recipient_word dispatch msg a ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last a=memory en a.
Proof.
intros D start Sys Active Site U P (hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & _) Floor Obs Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys W)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Obs as[(L & End)|(High & Order)].
- apply(witness_word_kept en last a rv (path_code _ _ C _ _ Root));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D Root Hp Hi ltac:(lia) Nib);try assumption;lia.
- apply(dispatch_witness_mark_cell input ctxt s0 k dispatch en last rv nib a D (reached_trans _ _ _ _ _ _ Sys Active) Site High Order Nib);[change(w2n hp<=scratchStart)in Hi;lia|exact Run].
Qed.
Import Qzea7 Qzd63.
Theorem dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning last bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory last a=memory st a) /\
(forall a,older_witness_word start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv LocalSite (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[|split;intros a _;change(memory(state_frame last)a=memory st a);now rewrite Eq].
change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(owned_mark_message_block_read_words en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(reached_return_time _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(owned_message_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,framed_table_word owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(state_frame last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(state_frame before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(state_frame en)a=memory st a);now rewrite Entry. }
split.
+ intros a Obs;apply Chain.
* exact(proj1(message_external_region en bs tx msg fence first owns a MarkG
(Cover _ _ (or_intror(conj eq_refl eq_refl))) (forget_recipient_order _ _ _ Obs))).
* exact(dispatch_witness_table_word input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a
D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+ intros a Older;apply Chain.
* left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
-- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ Older);pose proof(proj1(proj2 Older));lia.
* pose proof Gw as(hp & old & fresh & warm & Hp & _ & Max & BsFit & TxFit & Fence & Message & Header & _).
exact(returning_witness_keeps_older_word input ctxt s0 k sys before done_ lower hp bs a rv
D Sys SysW U P Hp Max ltac:(lia) Older Read ltac:(lia)).
Qed.
Theorem dispatch_block_lookup_words input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning last bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv
D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post & Keep & _).
exact(conj Post Keep).
Qed.
End Qzea8.

Module Qzea9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz50 Qz191 Qz7e Qz63 Qz5 Qz19d Qz993 Qz2a0 Qz995 Qz9b6 Qz1a3 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import Qzaeb Qz9c3 Qza12 Qz4b Qz510 Qz40a Qz162 Qz31f Qz19d.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Import Qzcdd Qzce0 Qz9ee.
Local Opaque guestAst guest_table tx_heap_env.
Import Qzce1.
Definition matched_account_return {F} root(start result lookup:state 64 F):=exists get final acc args ls value,
reached root start (function_body guestFn_get_account)get /\evaluate(function_body guestFn_get_account,get)=(Some(panSem.Return acc),final) /\
extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock get))=(Some(panSem.Return value),result) /\state_frame lookup=state_frame final.
Lemma ext_return_code_link {F} root (start ex ef:state 64 F) target ev:
reached root start ext ex ->code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\reached root start opttail after /\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup /\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
has_word lookup(strlit "addr")target /\state_frame ef=state_frame codefin /\matched_account_return root start result lookup /\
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
{ exists get,endget,acc,[ValWord target];eexists;exists v;split;[exact GetAt|split;[exact Get|split;[exact Original|split;[exact Lookup|split;[exact OptBody|reflexivity]]]]]. }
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
End Qzea9.

Module Qzeaa.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c1.
Import Qz6c3 Qzd8d Qzd8a.
Import Qz6cc Qz6cd Qzdcc Qz6ce.
Definition guarded_delegation(p:prog 64):=match p with
|If _ (Seq (Call _ f _) _) Skip=>bool_decide(f=strlit "set_delegation")|_=>false end.
Example empty_depth_plan:invariant_check(fun p=>pure_statement p||guarded_delegation p)
(fun f=>bool_decide(f=strlit "prepare_dispatch"))depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delegation_arm_preserves {F}(en:state 64 F) (P:state 64 F->Prop)p:
(forall s site,reached depth_prepare en site s ->delegation_site site=false) ->
guarded_delegation p=true ->preserves_phrase depth_prepare en P p.
Proof.
intros Never Checked;unfold guarded_delegation in Checked;solve_mark_match Checked;apply bool_decide_spec in Checked;subst.
intros s r t At Prior Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
match type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[w]| |]|]eqn:G end;try solve[injection Run as _ <-;exact Prior].
destruct(negb(bool_decide(w=n2w 0)))eqn:Choice in Run.
- exfalso;lazymatch type of At with reached _ _ (If ?g ?yes ?no) _=>pose proof(branch_run g yes no s w G)as Step end;rewrite Choice in Step;cbn in Step.
pose proof(reached_child _ _ _ _ _ _ At Step)as Arm.
lazymatch type of Arm with reached _ _ (Seq ?a ?b) ?u=>pose proof(reached_child _ _ _ _ _ _ Arm (seq_left_run a b u))as Call end.
pose proof(Never _ _ Call)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as _ <-;exact Prior.
Qed.
Theorem empty_depth_preserves {F}(en:state 64 F) ev msg te (P:state 64 F->Prop) r t:
(forall s t,memory_globals t=memory_globals s ->P s ->P t) ->
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word(n2w 0) ->
(forall entry,reached depth_prepare en dispatch_body entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->
gas_cell entry ev 112=panSem.Word msg ->P entry ->forall out fin,evaluate(dispatch_body,entry)=(out,fin) ->
finish_or_error out ->P fin) ->
evaluate(depth_prepare,en)=(r,t) ->finish_or_error r ->P en ->P t.
Proof.
intros Same M Ev Fr Cells V Ext Link Zero Data Run Flow Init.
assert(De:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(fun s site=>empty_depth_no_delegation en s ev msg te site (proj1 M) Ev De V Link Zero)as Never.
assert(Auth:dispatch_prefix_frame en(ev+n2w 112)%w depth_authorizations).
{ apply(authorization_message_cell en ev msg M Ev Cells V Ext (proj1 Fr)).
intros p s args b ls rt At Here;pose proof(Never _ _ At)as N.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate N. }
assert(Keep:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound _ _ P Same _ _ _ _ _ empty_depth_plan).
- intros p Q;apply orb_true_iff in Q as[Pure|Arm];[|exact(delegation_arm_preserves en P p Never Arm)].
intros s out z At Prior E _;exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z out (path_code _ _ (proj1 M) _ _ At) E) Prior).
- intros site f args Q Here;apply bool_decide_spec in Q;subst f.
intros s b ls rt o z At Prior Enter E Good;pose proof Enter as(vs & Args & L & _).
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(path_code _ _ (proj1 M) _ _ At)Fn L)as ->.
assert(Root:reached depth_prepare en dispatch_body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[apply(called_run _ _ _ _ _ _ _ Enter)|apply(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 M) depth_keeps_active At))as G.
exact(Data _ Root (eq_trans G Ev) (original_dispatch_message en s ev msg site args (proj1 M) V Auth At Here)(Same s (set_locals ls(dec_clock s)) eq_refl Prior)o z E Good). }
apply(Keep _ r _ (reached_root _ _) Init Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Qzeaa.

Module Qzeab.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz2ff Qz17 Qz22 Qz437 Qz2f0 Qz2c9 Qz73e Qz9d5 Qz9c1 Qz60f Qz5f2 Qz5f Qz2f7 Qz9d6 Qz9df Qz4b9 Qz2ec Qz4b7 Qz2b2 Qzdb Qz46c Qz4d0 Qz6d7 Qz1 Qz46 Qz2a3 Qz196 Qz4ba Qz2ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qze5 Qz2b4.
Import Qzd14 Qzd8a Qz50 Qz6d2 Qz1a2 Qz195 Qz46a.
Lemma preparation_open_field_path {F}(start s:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start preparation s ->
exists en z msg ret,reached Qz1d.entry_call start frame_open_body en /\
has_word en(strlit "msg")msg /\has_word en(strlit "kind")(n2w 0) /\has_word s(strlit "msg")msg /\
evaluate(frame_open_body,en)=(Some(panSem.Return ret),z) /\state_frame s=state_frame z /\clock s=clock z.
Proof.
intros C R.
destruct preparation_origins as(_ & B & D).
destruct checked_child_restore_parents as(_ & _ & _ & _ & _ & _ & _ & _ & A).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl)as(u & Ready & Step).
unfold Qz46c.after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
match goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>exists en,z,m,rv end.
split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|auto]]].
Qed.
Import Qzdc8 Qzd91 Qz843.
Theorem initialized_preparation_heap input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start preparation s ->lower<=clock s ->active_child s child ->
exists en msg,reached Qz1d.entry_call start frame_open_body en /\has_word en(strlit "msg")msg /\
gas_cell s child 112=panSem.Word msg /\w2n msg+176<=scratchStart /\
(forall a,w2n a<scratchStart ->memory s a=memory en a).
Proof.
intros D start U P At Time Active.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(preparation_open_field_path start s C At)as(en & z & msg & ret & Open & Msg & Kind & Arg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P At Time)as(m & Arg' & Ext);unfold has_word in Arg,Arg';rewrite Arg in Arg';injection Arg' as <-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(opening_uses_clock en z _ Run)as Tick.
destruct(opening_entry_arenas start en (lower+1) M B U P Open ltac:(lia))as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L;destruct(gas_cell en msg 40)as[g]eqn:G;destruct(gas_cell en msg 48)as[bank]eqn:Bank.
pose proof(returned_frame_open_length en z parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Len.
destruct(frame_open_disjoint_memory en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap) Room L Len G Bank Run)as(f & _ & _ & Ef & _ & Field & _).
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body en (strlit "evm_empty") D Open ltac:(cbn;auto))as Empty.
destruct(opening_heap_frame en z parent(n2w 0)msg hp fp sp ret Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Len Ev Cur Kind Msg Run)as(_ & Keep & _).
unfold active_child in Active;rewrite(f_equal (@globals _ _) End:globals s=globals z),Ef in Active;injection Active as <-.
exists en,msg;split;[exact Open|split;[exact Msg|]].
rewrite(f_equal (@memory _ _) End:memory s=memory z);split;[unfold gas_cell;now rewrite(f_equal (@memory _ _) End:memory s=memory z)|auto].
Qed.
Theorem initialized_preparation_field input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start preparation s ->lower<=clock s ->active_child s child ->
exists msg,gas_cell s child 112=panSem.Word msg /\w2n msg+176<=scratchStart.
Proof.
intros D start U P At Time Active.
destruct(initialized_preparation_heap input ctxt s0 k s child lower D U P At Time Active)as(en & msg & _ & _ & V & Ext & _).
exists msg;auto.
Qed.
End Qzeab.

Module Qzeac.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
Import Qz962 Qz72 Qz63 Qz3c.
Import Qzd8f Qz4c2.
Theorem heap_message_record_layout {F} (s t:state 64 F) parent kind msg ret :
mapped s ->guest_arenas s ->w2n msg+176<=scratchStart -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\gas_cell t child 112=panSem.Word msg /\scratchStart<=w2n rec /\(rec+n2w 16)%w<>(msg+n2w 48)%w.
Proof.
intros Map Arenas Range Ev Cont K Msg E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_publishes_message entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:guest_arenas v) by exact(frame_new_keeps_arenas entry u _ Map Arenas New Logic.I).
destruct(frame_open_tail_record_floor v z child parent kind msg ret Cv Av Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New))
as(ptr & Cur & Floor);try exact Ch;try exact Tail;try solve[unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
destruct(frame_open_publishes_message s _ parent kind msg ret Map Ev Cont K Msg E) as(actual & record & Eq & Act & Active & Gap & Geom & Stored).
rewrite Result in Eq;injection Eq as <-;change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord record)) in Active;
rewrite Cur in Active;injection Active as <-.
exists child,ptr;split;[exact Result|split;[exact Act|split;[exact Cur|split;[exact Gap|split;[exact Geom|split;[exact Stored|]]]]]].
split;[exact Floor|].
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by(unfold scratchStart in Range,Floor;pose proof(proj1 Geom);change(dimword 64) with 18446744073709551616 in *;lia);lia.
Qed.
End Qzeac.

Module Qzead.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.




Import Qz6cb.

Import Qzd8a Qzd8d Qz6de Qz984.
Import Qze80 Qzafd Qz4d6.


Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Import Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2.
Import Qz2f1 Qz2f3.
Import Qz22 Qz1a2.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import Qz4c6 Qz4c7 Qz4c5.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6.
Import Qz5e7 Qz5e8.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6c9 Qz6ce Qz6cf Qz6d0 Qz6cd.
Import Qz6cc Qz6d8 Qz6d1 Qz6db Qz6dd Qz5f.
Import Qz4ff Qz484 Qz482 Qz481.
Import Qz60f Qz5f2 Qz9e0 Qz2ac Qz4ac Qz1ad Qz52.
Import Qzeaa Qz4ab Qz39b Qzdcc Qzdca.
Import Qz31c Qz322 Qz2a0 Qz321 Qz191 Qz6d7 Qz334 Qz9d6 Qzeab Qzd14 Qzeac Qz390 Qz2c8 Qz469 Qz1a3.
Theorem reached_preparation_record_floor input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start preparation s ->lower<=clock s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
destruct(heap_message_record_layout op z parent(n2w 0)msg ret (path_mapped _ _ _ _ M Open) Arena Ext Ev Cur K Arg Run)as(ch & rec & _ & _ & R & _ & _ & _ & Low & _).
exists rec;rewrite(f_equal (@globals _ _) End:globals s=globals z);auto.
Qed.
End Qzead.

Module Qzeae.
Import Base.
Import panLang.
Import panSem panProps.
Import Qz431 Qz465 Qz7e Qz461 Qz51.

Open Scope N_scope.

Theorem reached_ordinary_while_entries {F}(root:prog 64)(start:state 64 F)
(P:state 64 F->Prop) g b:
(forall s t,memory_globals t=memory_globals s ->P s ->P t) ->
ordinary_with_bytes b=true ->preserves_phrase root start P b ->
forall s q t,reached root start (While g b)s ->P s ->reached(While g b)s q t ->
exists head,reached root start (While g b)head /\P head /\
((q=While g b /\t=head) \/
(reached root start b(dec_clock head) /\P(dec_clock head) /\reached b(dec_clock head)q t)).
Proof.
intros Same Ordinary Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> q t Head Live At.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & u & Edge & Within)].
- exists s;repeat first[assumption|reflexivity|left|split].
- inversion Edge;subst.
+ exists s;split;[exact Head|split;[exact Live|right]].
exact(conj(reached_child _ _ _ _ _ _ Head Edge)
(conj(Same s (dec_clock s) eq_refl Live) Within)).
+ assert(StepBody:reached root start b(dec_clock s)).
{ eapply reached_child;[exact Head|eapply while_body_run;eassumption]. }
assert(Initial:P(dec_clock s))by exact(Same s (dec_clock s)eq_refl Live).
assert(Iteration:evaluate(b,dec_clock s)=(None,u)).
{ match goal with Run:evaluate(b,dec_clock s)=(?result,u),
Next:?result=None \/?result=Some Continue|-_ =>
pose proof(byte_flow_sound b Ordinary _ _ _ Run)as Outcome;
destruct Next as[-> | ->];[exact Run|contradiction]
end. }
assert(Decrease:clock u<clock s).
{ pose proof(evaluate_clock _ _ _ _ Iteration)as Le;change(clock u<=clock s-1)in Le;lia. }
exact(IH (clock u) Decrease u eq_refl q t (reached_child _ _ _ _ _ _ Head Edge)
(Body _ _ _ StepBody Initial Iteration Logic.I)Within).
Qed.
End Qzeae.

Module Qzeaf.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz7e Qz19d Qz3e Qz2f4 Qz431 Qz4bf.
Import Qz465 Qz461 Qzeae Qz466 Qz51 Qz31f Qz19b.
Section Prefix.
Variables (mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint reached_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else match p with
|Dec _ _ _ b=>reached_prefix_check b
|Seq a b=>reached_prefix_check a &&reached_prefix_check b &&(excludes_site mark allow b ||invariant_check leaf callee a)
|If _ a b=>reached_prefix_check a &&reached_prefix_check b
|While _ b=>reached_prefix_check b &&ordinary_with_bytes b &&invariant_check leaf callee b
|DecCall _ _ f _ b=>allow f &&(excludes_site mark allow b ||callee f) &&reached_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Theorem reached_prefix_sound p:reached_prefix_check p=true ->forall s q t,code s=guest_table ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[reached_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(child_code _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st (set_var m val st) eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(excluded_reach mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(invariant_check_sound root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix & Ordinary) & Body).
destruct(reached_ordinary_while_entries root start P e p same Ordinary
(invariant_check_sound root start P same leaf callee leaves calls _ Body) st site fin Root Init At)
as(head & AtHead & Live & [(_ & ->)|(BodyAt & BodyLive & InBody)]).
+ exact Live.
+ assert(StartCode:code start=guest_table)by(rewrite <-(reached_code _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _ (path_code _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst [handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Effect) & Rest);inversion Edge;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(excluded_reach mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls (DecCall m (shape_of val) m0 l x) m0 l Paid (conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End Qzeaf.

Module Qzeb0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qzeaf Qz6ce Qz3a5 Qz4b Qz162.




Definition warm_prefix_queries:=List.map strlit ["get_pre_state_account";"is_account_alive";"ext_code_of"].
End Qzeb0.

Module Qzeb1.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.




Import Qz6cb.

Import Qzd8a Qzd8d Qz6de Qz984.
Import Qze80 Qzafd.


Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Import Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2.
Import Qz2f1 Qz2f3.
Import Qz22 Qz1a2.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qzda Qz4bd Qz4c0 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import Qz4c6 Qz4c7 Qz4c5.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6.
Import Qz5e7 Qz5e8.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c4.
Import Qz6c9 Qz6ce Qz6cf Qz6d0 Qz6cd.
Import Qz6cc Qz6d8 Qz6d1 Qz6db Qz6dd Qz5f.
Import Qz4ff Qz484 Qz482 Qz481.
Import Qz60f Qz5f2 Qz9e0 Qz2ac Qz4ac Qz1ad Qz52.
Import Qzeaa Qz4ab Qz39b Qzdcc Qzdca.
Import Qz31c Qz322 Qz2a0 Qz321 Qz191 Qz6d7 Qz334 Qz9d6 Qzeab Qzd14 Qzeac Qz390 Qz2c8 Qz469 Qz1a3.
Import Qzead Qzd0c Qz973 Qz972 Qz974 Qz4d1 Qz4d6 Qz436.
Import Qz3a5 Qz4b Qz162 Qz6b8 Qz6c8 Qz9e3 Qz5d6.
Import Qzeb0 Qz4c1.
Definition warm_set_site(p:prog 64):=match p with
|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_set")&&matches_table warm_addresses xs
|_=>false end.
Definition prior_query_members:=Eval vm_compute in grow_preparation 16 warm_prefix_queries.
Definition prior_query_name(f:funname):=existsb(fun g=>bool_decide(f=g)) prior_query_members.
Definition prior_query_check f:=prior_query_name f &&match FLOOKUP guest_table f with
|Some(_,(p,_))=>invariant_check pure_statement (call_frame_check heap_query fixed_buffer 16 15)p
|None=>false end.
Example prior_query_writers:forallb prior_query_check warm_prefix_queries=true /\
forallb(excluded_entry warm_set_site prior_query_name)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzeb1.

Module Qzeb2.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.




Import Qz6cb.

Import Qzd8a Qzd8d Qz6de Qz984.
Import Qze80 Qzafd.


Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Import Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2.
Import Qz2f1 Qz2f3.
Import Qz22 Qz1a2.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qzda Qz4bd Qz4c0 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import Qz4c6 Qz4c7 Qz4c5.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6.
Import Qz5e7 Qz5e8.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c4.
Import Qz6c9 Qz6ce Qz6cf Qz6d0 Qz6cd.
Import Qz6cc Qz6d8 Qz6d1 Qz6db Qz6dd Qz5f.
Import Qz4ff Qz484 Qz482 Qz481.
Import Qz60f Qz5f2 Qz9e0 Qz2ac Qz4ac Qz1ad Qz52.
Import Qzeaa Qz4ab Qz39b Qzdcc Qzdca.
Import Qz31c Qz322 Qz2a0 Qz321 Qz191 Qz6d7 Qz334 Qz9d6 Qzeab Qzd14 Qzeac Qz390 Qz2c8 Qz469 Qz1a3.
Import Qzead Qzd0c Qz973 Qz972 Qz974 Qz4d1 Qz4d6 Qz436.
Import Qz3a5 Qz4b Qz162 Qz6b8 Qz6c8 Qz9e3 Qz5d6.
Import Qzeb0 Qz4c1.
Import Qzeb1.
Section Prewarm.
Context {F:Type}(en:state 64 F)(a:word 64)(initial:word_lab 64).
Hypothesis C:code en=guest_table.
Hypothesis Spatial:forall site st leaf ys b l sh,reached dispatch_body en site st ->
calls_here site leaf ys ->fixed_buffer leaf=true ->Qz7e.entry_call st leaf ys b l sh ->
table_writes_separate b(set_locals l(dec_clock st))a.
Hypothesis Semantic:forall site name ys,heap_query name=true ->calls_here site name ys ->warm_set_site site=false ->
preserves_invocation dispatch_body en (tracked_word a initial)site name ys.


End Prewarm.
End Qzeb2.

Module Qzeb3.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qzeaf Qz6ce Qz3a5 Qz4b Qz162.
Import Qzeb0 Qz46.
Lemma fee_outside_offsets {F}(s:state 64 F) f args b ls rt ev addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->fee_entry f=true ->
Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true) by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(excluded_body foreign_fee_store fee_member fee_store_table s f args b ls rt C Enter Member) as Region.
assert(NoChange:keeps_key(strlit "ev")leaves_active b=true).
{ apply(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ C Enter).
unfold fee_entry in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s)) in *;split.
- intros a e q dst v At D V;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Check.
change(negb(fee_store_ok a e)=false) in Check;apply Bool.negb_false_iff in Check.
destruct(actual_fee_store a e Check) as(i & I & -> & Sc);destruct(scalar_rhs_value _ _ _ Sc V) as(w & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C NoChange At)) as G.
rewrite(gas_address_eval q _ ev i (eq_trans G Ev)) in D;injection D as <-;split;[|exact Logic.I].
exact(Below i I).
- intros a e q dst At;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Bad;discriminate Bad.
Qed.
End Qzeb3.

Module Qzeb4.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd Qz973 Qz972 Qz974 Qz97f Qz19b Qz1c8 Qz97b Qz97e Qz983 Qz6de Qz97c.
Import Qzd0c Qzeb2 Qzeb1 Qzeb0 Qzeb3.
Import Qz249 Qzae9 Qz684 Qza12 Qz49.
Theorem reached_empty_sender_high input ctxt s0 k s t addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start empty_sender_call s ->scratchStart<=w2n addr ->evaluate(empty_sender_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start Root Floor Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
destruct(returning_local_call s t (Some(strlit "a")) _ _ Run)as(p & l & sh & v & z & Enter & Body & Exit & _).
pose proof Enter as(args & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals l(dec_clock s))in *.
assert(At:reached Qz1d.entry_call start(function_body guestFn_acct_empty)en)by(eapply reached_child;[exact Root|eapply called_run;exact Enter]).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Body)as(vs & b & ls & rt & val & mid & last & A & L & Re & Make & _ & Tail & Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs = _=>assert(Site:calls_here (function_body guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity) end.
lazymatch type of Site with calls_here _ _ ?xs=>assert(Entry:Qz7e.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply returned_bind_has_clock;exact Body]]. }
assert(G:global_word start(strlit "empty_trie_root"))by(change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(account_constructor_writes start en _ _ b ls rt addr M (declaration_base _ _ _ D) G At Site Entry Floor)as Foot.
assert(Ce:code en=guest_table)by exact C.
pose proof(run_memory_cell _ (set_locals ls(dec_clock en))addr Ce Foot (_,_) (reached_root _ _) (Qz2b8.checked_callee _ _ _ _ _ _ Ce Entry) _ _ Make)as Keep.
change(memory(state_frame t)addr=memory s addr);rewrite Exit,Close,(direct_return_frame _ _ _ _ Tail);exact Keep.
Qed.
End Qzeb4.

Module Qzeb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz63 Qz4b Qz162 Qz17 Qz1 Qz159 Qz79b Qz5d2 Qz3ac Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz954 Qz510 Qz195 Qz60 Qz2a0 Qz40a.
Import Qz2f5 Qzae9 Qz9ee Qzcde Qzcdf Qzc6c Qz356.
Import Qzb06.
Import SourceSemantics Parameters.
Import Qz19d Qz1d Qz437 Qz7e Qz17 Qz50 Qzeb4 Qza12 Qz461.
Theorem reached_optional_return_high input ctxt s0 k s t ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros D start Site Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Site)as Cs;rewrite get_account_shape in Site,Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Run)as(args & pc & ls & rt & val & z & last & A & L & _ & Get & Post & Tail & Final).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite Cs in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]];intros a High.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
change(memory(state_frame t)a=memory z a);rewrite Final,(direct_return_frame _ _ _ _ End).
destruct(if_or_skip _ _ _ _ Test)as[(flag & V & Nonzero & Call)| ->];[|reflexivity].
assert(Guard:reached Qz1d.entry_call start(If empty_sender_test empty_sender_call panLang.Skip)b)by(eapply reached_child;[exact Post|apply seq_left_run]).
assert(Active:reached Qz1d.entry_call start empty_sender_call b).
{ eapply reached_child;[exact Guard|];pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b flag V)as Choice.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|exact Choice]. }
exact(reached_empty_sender_high input ctxt s0 k b u a D Active High Call).
Qed.
End Qzeb5.

Module Qzeb6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b6.
Import Qz6bf Qz4c8.
Import SourceSemantics.
Import Qz1a2 Qzdb Qz5da Qz6b7 Qz2a3 Qzd0c Qzafd Qz9e2 Qz99a Qz9e3 Qzaea Qz6c0 Qz2ff Qz5e9 Qz6b8 Qz4d1.
Import Qz60f.

Import Qz9b7 Qzd0d Qz9c3 Qzd16 Qzd17 Qzd15 Qz9b8 Qz2f5.

Local Opaque guestAst guest_table.
Import Qzd18 Qz9ee Qzcde Qzcdf Qzd19 Qzc77 Qz99a Qz9e5.
Import Qzb06.
Import Qzd52 Qzd04 Qz67a Qz9f5 Qzae8 Qze6d.
Import Qz50 Qz9ff.
Import Qzea9 Qzeb5 Qz6de.
Lemma matched_account_return_mark input ctxt s0 k root rootst result lookup addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start root rootst ->matched_account_return root rootst result lookup ->scratchStart<=w2n addr ->memory lookup addr=memory result addr.
Proof.
intros D start Root (get & final & acc & args & ls & value & Visit & Get & Args & Lookup & Body & Frame) Floor.
destruct(reached_optional_return_high input ctxt s0 k get final acc D (reached_trans _ _ _ _ _ _ Root Visit) Get)as(ys & ls' & v & z & A & L & E & High).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in A;rewrite Args in A;injection A as <-.
rewrite Lookup in L;injection L as <-;rewrite Body in E;injection E as <- <-.
change(memory(state_frame lookup)addr=memory result addr);rewrite Frame;exact(High addr Floor).
Qed.
End Qzeb6.

Module Qzeb7.
Import Qzd62.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Import Qzd6b Qzd77.
Lemma message_group_block_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->active_block_transaction_tables s bs pl rows n bo arr tx log builder.
Proof.
intros Cover(hp & old & fresh & warm & Hp & Al & Hi & BG & TG & MG & Top & End & Bs & Ts & Block & Tx & Warm & Group & Names & Bounds).
exists hp,old,fresh;split;[exact Hp|split;[exact Al|split;[exact Hi|split;[exact BG|split;[lia|split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|]]]]]]]]].
assert(RowIncluded:forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->owns b len)by(intros b l O;apply Cover;now left).
split.
- rewrite map_app in Names;revert Names;generalize(map table_address warm);generalize(map table_address(old++fresh));intros xs ys;induction xs as[|a xs IH];intros Clean;[constructor|inversion Clean as[|? ? No Tail];subst;constructor;[intro I;apply No;apply in_or_app;now left|exact(IH Tail)]].
- split;[|intros b len O;exact(Bounds _ _ (RowIncluded _ _ O))].
destruct(same_table_members s hp owns ((old++fresh)++warm) (old++fresh) ltac:(intros;apply in_or_app;now left) Group)as(Has & Separated).
split;[|exact Separated];intros r R;destruct(Has r R)as(Ready & Apart);split;[exact Ready|];intros b len c k O Seg;exact(Apart _ _ _ _ (RowIncluded _ _ O) Seg).
Qed.
End Qzeb7.

Module Qzeb8.
Import Qzd62.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77.
Import Qzea8 Qzdfc Qzea9 Qzeb6 Qz4c6.
Import Qzea7 Qzd63 Qze70 Qzeb7.
Theorem dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
(forall a,older_witness_word start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(owned_mark_message_transaction_words mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & Wa).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>dispatch_recipient_word dispatch msg a \/older_witness_word start bs a).
assert(Obs:forall a,protected a ->framed_table_word owns a).
{ intros a [Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _ (or_intror(conj eq_refl eq_refl))) (forget_recipient_order _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+ apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:message_tables_owning result bs tx msg fence first owns /\forall a,protected a ->memory result a=memory after a).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|intros a _;change(memory(state_frame result)a=memory after a);now rewrite Hit].
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_mark_message_transaction_words m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & Wz).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
destruct(dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time)as(End & Wb & Earlier).
split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(state_frame result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(state_frame m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr & Wr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & MsgBase & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz9e5.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(owned_message_code_return_words lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Code)as(End & Wc).
pose proof(proj2(active_code_return_with_older_words lookup codefin bs pl rows n bo arr tx log builder cv
(path_mapped _ _ _ _ M Root) (message_group_block_rows lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)
Buf (proj1 Order)(proj2 Order) Code))as CodeOlder.
split;[change(message_tables_owning(state_frame ef) bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->
memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(state_frame ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(state_frame mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(forget_recipient_order _ _ _ O))|].
destruct O as[(_ & Limit)|(High & _)];[apply Old;lia|].
exact(matched_account_return_mark input ctxt s0 k (function_body guestFn_ext_code_of) ex result lookup a
D (reached_trans _ _ _ _ _ _ Sys Site) Matched High).
- intros a Earlier;apply Chain;[now right| |].
+ exact(CodeOlder a (older_witness_word_min _ _ _ Earlier) (proj1(proj2 Earlier))).
+ apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
Theorem dispatch_ext_code_words input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover
D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final & Keep & _).
exact(conj Final Keep).
Qed.
End Qzeb8.

Module Qzeb9.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77 Qzd68 Qze94 Qze83 Qze95 Qz903 Qzded Qze88.
Import Qz4c6 Qzdd2 Qz46 Qz2e4 Qze89 Qze9a Qze9c Qze9e Qzea0 Qze99 Qzea1 Qz4ab Qze5 Qze7a Qze81.
Import Qzea2 Qzeb8 Qzea8 Qze8f Qzdd4 Qze77 Qzdd5 Qze7f Qz352 Qz4c8 Qze80 Qze7e Qz6de.
Theorem system_dispatch_message_tables input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome raised rv,ended) ->active_message_tables ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site raised _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome raised rv,last))in Eval.
destruct(unary_finished_with_continuation raised dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,z) /\state_frame end_post=state_frame z).
{ destruct raised;[exact(exceptional_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)|exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)]. }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(delegation_guard_tables input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor (fun _=>Handle) R)as End.
change(active_message_tables(state_frame ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
End Qzeb9.

Module Qzeba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3 Qz5 Qz4c2 Qz72.
Open Scope N_scope.
Example open_preserves_arenas_check:arena_check(add_arena_routine opening_routines(strlit "frame_new"))(function_body guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem open_preserves_arenas {F}:@arena_effect F (function_body guestFn_frame_open).
Proof. apply(arena_check_sound _ (extend_arena_env _ _ opening_routines_arenas) _ open_preserves_arenas_check). Qed.
End Qzeba.

Module Qzebb.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz2ff Qz17 Qz22 Qz437 Qz2f0 Qz2c9 Qz73e Qz9d5 Qz9c1 Qz60f Qz5f2 Qz5f Qz2f7 Qz9d6 Qz9df Qz4b9 Qz2ec Qz4b7 Qz2b2 Qzdb Qz46c Qz4d0 Qz6d7 Qz1 Qz46 Qz2a3 Qz196 Qz4ba Qz2ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qze5 Qz2b4.
Import Qzd14 Qzd8a Qz50 Qz6d2 Qz1a2 Qz195 Qz46a.
Import Qzeab Qz1a3 Qzeba Qz6dd Qz6db Qz4ac Qz6d8 Qz6d1 Qz6de Qz4c6 Qzd8d Qz9e0 Qz51 Qz38f.
Theorem opened_slot_order_at_dispatch {F}(start x en entry:state 64 F) lower child a:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->
reached preparation x depth_prepare en ->memory_globals en=memory_globals x ->
reached depth_prepare en dispatch_body entry ->w2n child<=w2n a ->dispatch_order entry a.
Proof.
intros M B U P Rx T (Fr & Ev & rec & Cur & Gap) Re Eq Visit Above;pose proof(proj1 M)as C.
destruct(preparation_open_field_path start x C Rx)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick.
pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
destruct(open_preserves_arenas op z _ (path_mapped _ _ _ _ M Open) Arena Run Logic.I)as(hp & fp & sp & Ptr & Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:guest_arenas en).
{ exists hp,fp,sp;split;[unfold arena_pointers;rewrite G,(f_equal (@globals _ _) End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(path_code _ _ C _ _ Depth)as Ce.
destruct(reached_depth_record_order start en C Depth)as(_ & other & R & Init);rewrite G,Cur in R;injection R as <-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(depth_observed_arenas start en u q M B Depth A Path Observer)].
destruct(depth_reached_order en u (w2n rec)q Ce Init Path Observer)as(lo & hi & Lo & Hi & Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qzebb.

Module Qzebc.
Import Qz1a3 Qz10 Qzc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz7e Qz191 Qz4d0 Qz47b Qz5 Qz3 Qz38f Qz2a3 Qz17 Qz9e1 Qz9e0 Qz9df Qz51 Qz1d Qz19d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze7b Qze7a Qz38f Qz4b9 Qze7c.
Import Qze02 Qze01 Qze7d.
Definition journal_child_exit {F}(raised:bool)(s finish t:state 64 F)(ret:v 64):Prop:=
if raised then exists h last,reached process_child_tail s prep_handler h /\state_frame h=state_frame finish /\evaluate(prep_handler,h)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->snapshot_matches h)
else child_prepare_exit false s finish t ret.
Lemma journal_child_preparation_path_with_outcome {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(process_child_tail,s)=(Some(panSem.Return ret),t) ->
journal_child_exit false s s t ret \/exists raised depth finish val,reached process_child_tail s preparation s /\reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
evaluate(depth_prepare,depth)=(preparation_outcome raised val,finish) /\journal_child_exit raised s finish t ret /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return ret),t)).
Proof.
intros C Run.
assert(Site:reached process_child_tail s (Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
change(evaluate(Seq Skip(Seq preparation prepared),s)=(Some(panSem.Return ret),t))in Run.
rewrite skip_before_eval,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,s))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
- injection Run as -> ->;destruct(preparation_snapshot_frame s t ret C E)as(caller & last & At & Frame & Snap & Msg & Catch & Mem).
destruct(prepare_snapshot_message_handler caller last ret (path_code _ _ C _ _ At)Catch)as(d & fail & exn & h & Entry & In & Throw & H & J & MsgH & Handler & Back).
right;exists true,d,fail,exn;split;[exact Prep|split;[exact(reached_trans _ _ _ _ _ _ At In)|]].
assert(Fr:state_frame d=state_frame s)by congruence;split;[change(memory_globals(state_frame d)=memory_globals s);rewrite Fr;reflexivity|].
split;[exact Throw|split;[|intros _;reflexivity]].
exists h,last;split;[exact(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ At Handler))|split;[exact H|split;[exact Back|split;[exact Mem|split;[congruence|]]]]].
intros Kept;unfold snapshot_matches in *;rewrite J,Snap,(f_equal (@globals _ _) H:globals h=globals fail),Kept,(f_equal (@globals _ _) Frame:globals caller=globals s);reflexivity.
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
destruct(source_work_total statement_steps preparation s)as(work & W).
destruct(normal_preparation_mapped_trace s mid work C E W)as[(Data & _)|(d & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
+ left;exists mid;auto.
+ right;exists false,d,finish,v;split;[exact Prep|split;[exact At|split;[exact Entry|split;[exact Call|]]]].
split;[exists mid;exact(conj Post(conj Data Run))|intros Impossible;discriminate Impossible].
Qed.

Lemma journal_child_preparation_path {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(process_child_tail,s)=(Some(panSem.Return ret),t) ->
journal_child_exit false s s t ret \/exists raised depth finish val,reached process_child_tail s preparation s /\reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
evaluate(depth_prepare,depth)=(preparation_outcome raised val,finish) /\journal_child_exit raised s finish t ret.
Proof.
intros C Run;destruct(journal_child_preparation_path_with_outcome s t ret C Run)
as[Skip|(raised & depth & finish & val & Prep & Path & Frame & Call & Exit & Outcome)].
- now left.
- right;exists raised,depth,finish,val;exact(conj Prep(conj Path(conj Frame(conj Call Exit)))).
Qed.
End Qzebc.

Module Qzebd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzeaa Qz38f Qz51 Qzdb Qz4c6 Qz4ab Qz2e4 Qze5 Qz17 Qz2a5 Qz390 Qz5 Qz7e Qz19d Qz1d Qz45b.
Open Scope N_scope.
Definition journal_key:=strlit "journal_n".
Example dispatch_journal_check:call_global_check journal_key(enabled(checked_keys journal_key))dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem empty_depth_keeps_journal {F}(en t:state 64 F)ev msg te r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->gas_cell en msg 8=panSem.Word te ->
gas_cell en te 152=panSem.Word(n2w 0) ->evaluate(depth_prepare,en)=(r,t) ->finish_or_error r ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M Ev Fr Cells V Ext L Zero Run Flow.
set(P:=fun s:state 64 F=>FLOOKUP(globals s)journal_key=FLOOKUP(globals en)journal_key).
apply(empty_depth_preserves en ev msg te P r t);[|exact M|exact Ev|exact Fr|exact Cells|exact V|exact Ext|exact L|exact Zero| |exact Run|exact Flow|reflexivity].
- intros x y Eq Px;unfold P in *;now rewrite(f_equal snd Eq:globals y=globals x).
- intros entry Visit Active Value Prior o z E Good;unfold P in *.
rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ dispatch_journal_check entry z _ (path_code _ _ (proj1 M) _ _ Visit) E);exact Prior.
Qed.
End Qzebd.

Module Qzebe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qz6ce Qzd8a Qzd8d Qz6de Qz984 Qz2e4.
Import Qze80.

Import asm.
Import Qzdd5 Qz60 Qz2a0.
Import panLang.
Import Qze83 Qz903 Qze81 Qz9b6.
Import Qze95 Qze9d Qz162 Qzd77 Qz4b Qz2a5 Qz2ff Qze69 Qze8d Qze5.
Import Qze9f Qz6cf Qz4ff Qz484 Qz60f Qz17 Qz63 Qz2ac Qz6de Qz9ff.
Import Qze9e.
Import Qzea0 Qz4c6 Qz4c5 Qz4c8 Qz4c Qze80.
Theorem particular_message_store_away {F}(en s:state 64 F) ev msg addr a e dst value:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
(forall i,List.In i [104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_message_write(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Away At Mark Dest Value.
pose proof(dispatch_message_store_argument en s ev msg (Store a e) C Ev D Cell At Mark) as M.
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad) At Mark value Value) as(w & ->).
destruct(dispatch_message_offset a e Mark) as(i & In & ->).
rewrite(increment_eval s _ msg _ M) in Dest;injection Dest as <-;split;[|exact Logic.I].
exact(Away i In eq_refl).
Qed.
Lemma particular_dispatch_store_away {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(particular_message_store_away en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Below;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
Definition final_msg(a:exp 64):=match a with Op Add [Var Local m;Const i]=>bool_decide(m=strlit "msg") &&(bool_decide(i=n2w 112)||bool_decide(i=n2w 120))|_=>false end.
Definition final_store(p:prog 64):=pure_statement p ||match p with Store a e=>
dispatch_direct a e &&(dispatch_frame_write p ||final_msg a)|_=>false end.
Example final_store_check:invariant_check final_store (fun f=>bool_decide(f=strlit "compute_jumpdests")) after_delegation_test=true.
Proof. vm_compute;reflexivity. Qed.
Theorem final_dispatch_heap_word {F}(start en s t:state 64 F)lower child msg rv a:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a=memory s a.
Proof.
intros M B U P Root Ev Cells Fr Link At Low First Second Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;subst a;rewrite frame_slot_offset in Low by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) final_store _ _ _ _ final_store_check).
- intros p H u o z Visit Val E Good;unfold final_store in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;apply Bool.andb_true_iff in Direct as[Q Offset].
match type of Q with dispatch_direct ?dst ?val=true=>assert(Away:forall i,List.In i [104;112;120;168] ->dst=increment(strlit "msg")(n2w i) ->a<>(msg+n2w i)%w) end.
{ intros i Member ->;destruct Member as[<-|[<-|[<-|[<-|[]]]]];first[assumption|discriminate Offset]. }
unfold tracked_word in *;rewrite(particular_dispatch_store_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Q E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|exact Low|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I).
Qed.
End Qzebe.

Module Qzebf.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qz6ce Qzd8a Qzd8d Qz6de Qz984 Qz2e4.
Import Qze80.

Import asm.
Import Qzdd5 Qz60 Qz2a0.
Import panLang.
Import Qze83 Qz903 Qze81 Qz9b6.
Import Qze95 Qze9d Qz162 Qzd77 Qz4b Qz2a5 Qz2ff Qze69 Qze8d Qze5.
Import Qze9f Qz6cf Qz4ff Qz484 Qz60f Qz17 Qz63 Qz2ac Qz6de Qz9ff.
Import Qze9e.
Import Qzea0 Qz4c5 Qz4c8 Qze80.
Import Qz486 Qz4c6 Qz4c Qzebe.
Definition delegated_flag_store:prog 64:=Store(increment(strlit "msg")(n2w 168))(Const(n2w 1)).
Definition delegated_target_store:prog 64:=Store(increment(strlit "msg")(n2w 104))(Var Local(strlit "daddr")).
Example delegated_result_store_shape:delegated_result_tail=
Seq(Assign Local(strlit "code")(RField 0(Var Local(strlit "dcode"))))
(Seq(Assign Local(strlit "code_n")(RField 1(Var Local(strlit "dcode"))))(Seq delegated_flag_store delegated_target_store)).
Proof. reflexivity. Qed.

Theorem delegated_result_disabled {F}(en s t:state 64 F)child msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
evaluate(delegated_result_tail,s)=(None,t) ->gas_cell t msg 168=Word(n2w 1).
Proof.
intros M Ev Cells Link At Run;rewrite delegated_result_store_shape in At,Run.
destruct(sequence_normal_parts _ _ _ _ Run)as(u & A & B);destruct(sequence_normal_parts _ _ _ _ B)as(v & X & Y);destruct(sequence_normal_parts _ _ _ _ Y)as(z & Flag & Target).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ X))as Both.
pose proof(reached_child _ _ _ _ _ _ Both(seq_left_run _ _ _))as One.
pose proof(reached_child _ _ _ _ _ _ Both(seq_right_run _ _ _ _ Flag))as Two.
assert(Dom:memaddrs en(child+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
pose proof(dispatch_message_store_argument en v child msg delegated_flag_store (proj1 M) Ev Dom Link One eq_refl)as Mv.
pose proof(dispatch_message_store_argument en z child msg delegated_target_store (proj1 M) Ev Dom Link Two eq_refl)as Mz.
destruct(stored_word v z (increment(strlit "msg")(n2w 168))(Const(n2w 1)) _ (n2w 1) (increment_eval v _ msg _ Mv) eq_refl Flag)as(_ & Written & _).
set(e:=(Var Local(strlit "daddr"):exp 64)).
assert(Value:exists w,eval z e=Some(ValWord w)).
{ destruct(eval z e)as[val|]eqn:V.
- destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes en z _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) Two eq_refl val V)as(w & ->);eauto.
- exfalso;unfold delegated_target_store in Target;rewrite evaluate_eqn in Target;cbn[evaluate_body]in Target;rewrite(increment_eval z _ msg _ Mz)in Target;change(eval z e=None)in V;unfold e in V;rewrite V in Target;discriminate. }
destruct Value as(w & V).
destruct(stored_word z t (increment(strlit "msg")(n2w 104)) e _ w (increment_eval z _ msg _ Mz) V Target)as(_ & _ & Keep).
unfold gas_cell;rewrite Keep;[exact Written|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qzebf.

Module Qzec0.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77 Qzd68 Qze94 Qze83 Qze95 Qz903 Qzded Qze88.
Import Qz4c6 Qzdd2 Qz46 Qz2e4 Qze89 Qze9a Qze9c Qze9e Qzea0 Qze99 Qzea1 Qz4ab Qze5 Qze7a Qze81 Qzdd5.
Import Qzebf Qzebe.
Theorem delegation_guard_startup input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 168=Word(n2w 1) \/forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory gate a).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- right;apply(Finish gate (reached_trans _ _ _ _ _ _ At Visit) End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
left.
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_tables copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Entry Site) U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz).
pose proof(delegated_result_disabled en post z child msg Me Ev Cells Link (reached_trans _ _ _ _ _ _ Site Stores) Done)as Disabled.
assert(ArmFlag:gas_cell end_arm msg 168=Word(n2w 1))by(change(gas_cell(state_frame end_arm)msg 168=Word(n2w 1));rewrite Frame,Eq,Back;exact Disabled).
pose proof G as(hp & old & fresh & warm & Ptr & Alh & Hi & _ & _ & _ & MF & FT & _).
unfold gas_cell;rewrite(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End);[exact ArmFlag| | |].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n heap_limit)with scratchStart in Hi;lia.
+ intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
+ intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
Qed.
End Qzec0.

Module Qzec1.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb Qz39b.
Import Qz6cd.
Import Qz6ce Qzd8a Qzd8d Qz6de Qz984 Qz2e4.
Import Qze80.

Import asm.
Import Qzdd5 Qz60 Qz2a0.
Import panLang.
Import Qze83 Qz903 Qze81 Qz9b6.
Import Qze95 Qze9d Qz162 Qzd77 Qz4b Qz2a5 Qz2ff Qze69 Qze8d Qze5.
Import Qze9f Qz6cf Qz4ff Qz484 Qz60f Qz17 Qz63 Qz2ac Qz6de Qz9ff.

Import Qzea0 Qz4c6 Qz4c5 Qz4c8 Qz4c Qze80.
Import Qzebe Qze9e Qzea2.
Lemma dispatch_exact_frame_store {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->a=increment(strlit "msg")(n2w i) ->addr<>(msg+n2w i)%w) ->(forall i,List.In i [48;56;80] ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Away Below At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(particular_message_store_away en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
apply Below;exact Inside. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
Lemma dispatch_link_separated child msg:handler_frame_cells child ->frame_record child ->w2n msg+176<=scratchStart ->
(forall i,List.In i [104;112;120;168] ->(child+n2w 112)%w<>(msg+n2w i)%w) /\
(forall i,List.In i [48;56;80] ->(child+n2w 112)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size;split;intros i In Eq;[destruct In as[<-|[<-|[<-|[<-|[]]]]]|destruct In as[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in *;lia);pose proof(proj1 Fr);lia.
Qed.
Lemma dispatch_store_link_leaf {F}(en:state 64 F)child msg:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->
forall initial p,dispatch_final_leaf p=true ->forall s r t,reached dispatch_body en p s ->tracked_word (child+n2w 112)%w initial s ->
evaluate(p,s)=(r,t) ->tracked_word (child+n2w 112)%w initial t.
Proof.
intros M Ev Cells Fr Link Size initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s t r (path_code _ _ (proj1 M) _ _ At) Run) Before).
- destruct p;try discriminate Direct;destruct(dispatch_link_separated child msg Cells Fr Size)as(Msg & Frame).
unfold tracked_word in *;rewrite(dispatch_exact_frame_store en s t child msg (child+n2w 112)%w _ _ r M Ev Cells Link (fun i I _=>Msg i I) Frame At Direct Run);exact Before.
Qed.
Lemma final_dispatch_link {F}(en s t:state 64 F)child msg rv:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->
dispatch_order en(child+n2w 112)%w ->reached dispatch_body en after_delegation_test s ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->gas_cell t child 112=gas_cell s child 112.
Proof.
intros M Ev Cells Fr Link Size Order At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w 112)%w(gas_cell s child 112)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(dispatch_store_link_leaf en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(bitmap_order_frames_cell en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma delegated_result_link {F}(en s t:state 64 F)child msg:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->
reached dispatch_body en delegated_result_tail s ->evaluate(delegated_result_tail,s)=(None,t) ->gas_cell t child 112=gas_cell s child 112.
Proof.
intros M Ev Cells Fr Link Size At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w 112)%w(gas_cell s child 112)) delegated_result_tail).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(dispatch_store_link_leaf en child msg M Ev Cells Fr Link Size _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End Qzec1.

Module Qzec2.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qz52c Qze83 Qz6b0 Qz681 Qz5c9 Qz5c7 Qz2a0 Qzda Qz152.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd77 Qzded Qzd6b Qz5c4 Qz9f7 Qz889 Qz66d Qz67b.
Import Qzdfb Qzdfc Qze84.
Theorem warm_message_words {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->locals t=locals s /\message_tables_owning t bs tx msg fence first owns /\
forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M K Ev (D & Slot) MsgSlot G Bs Tx Fam Fit Q Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(returning_sequence warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:state_frame z=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
set(row:=Build_record_table 152 20 24 4).
destruct(owned_message_record_set setter_entry fin bs tx msg fence first owns warm_fields row tab key (n2w 1) rv Bs Tx Fam G (or_introl eq_refl) MsgSlot M eq_refl eq_refl eq_refl Fit Q SetCall)as(Group & Keep).
split;[exact Names|split].
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Outer,EndFrame,Inner;exact Group.
- intros a [(b & len & O & Cell)|High];change(memory(state_frame t)a=memory s a);rewrite Outer,EndFrame,Inner.
+ exact(Keep b len a O Cell).
+ exact(bounded_setter_word setter_entry fin tab key (n2w 1) rv M eq_refl eq_refl eq_refl (owned_message_row_bound setter_entry bs tx msg fence first owns warm_fields row tab G (or_introl eq_refl) MsgSlot) SetCall a High).
Qed.
End Qzec2.

Module Qzec3.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz3 Qz5 Qz7e Qz17 Qz5f5 Qz3a5 Qz19d Qz1 Qz60f Qz5f2 Qz349 Qz34b Qz9d7 Qzdb Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db Qz5f6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9dc Qz972 Qz973 Qz655 Qz653 Qz4b Qz46 Qz162 Qz9dd Qz1a3 Qz9b4.
Import SourceSemantics.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659 Qz50 Qz22 Qz437 Qze5.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Local Opaque guestAst.
Import Qz2ff Qz9df Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz2e4 Qz4ab Qz4b5 Qz2b7 Qz31f Qzd8a Qzdcd Qz322 Qz51 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz50 Qz2f0 Qz4c9 Qz4c6.
Import Qzafd Qz9d2.
Import Qzb02 Qz6b0 Qz6af Qz183 Qz162 Qz5f Qz998 Qzdcf Qz46.
Import alignment.
Import Qzdd0.
Import Qzdd1 Qzdd2 Qz4c6 Qzd88 Qzc7 Qzca.
Import lemmas.
Import asm.
Import panLang.
Import Qzdd3 Qz34b Qz196 Qz1a2 Qz431 Qz2f4 Qz31f Qz152.
Import Qz49 Qz63 Qzdd4 Qz995 Qz9b6.
Local Opaque guestAst guest_table evaluate.
Import Qza12.
Import Qz191 Qzbd Qz50.
Import Qze81 Qz5e6 Qz903 Qz684 Qz1b Qz4b Qz162 Qz14f Qza4 Qz17e.
Import Qze82 Qz183 Qz161 Qz1a6 Qz464 Qz7f Qz51.

Import Qz52c Qz6b0 Qz681 Qz5c9 Qz5c7 Qz2a0 Qzda Qz152.
Import Qze99 Qzec2 Qzdfc.
Import Qzd77 Qzded Qzd6b Qz5c4 Qz9f7 Qz889 Qz66d Qz67b.
Import Qzde8 Qze84 Qze5.
Import Qze96 Qze82 Qze83.
Theorem finished_warming_words {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\forall a,framed_table_word owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run;pose proof(reached_root dispatch_copy_rest copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & fin & Args & Look & _ & Test & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ (proj1 M) Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom & _ & Byte & _).
assert(Km:has_word mid(strlit "daddr")key)by(unfold mid,restored_bindings,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:leaf_table_slot mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold gas_cell;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:gas_cell mid msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h & o & f & w & Ptr & Al & Hi & _).
assert(Gm:message_tables_owning mid bs tx msg fence first owns).
{ refine(owned_message_tables_frame copied mid bs tx msg fence first owns h h G Ptr _ Al (conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl) Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(seq_done _ _ _ _ Tail)as(warmed & Branch & End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(paid_message_tables mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold has_word;rewrite Nm;exact Km|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_ & _ & Paid);now rewrite(Paid a X Y),Mem.
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(paid_message_tables mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_message_words paid warmed child tab key bs tx msg fence first owns (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & Keep).
split;[unfold has_word;rewrite Nw;exact Kp|split;[exact Gw|]].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_ & _ & Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qzec3.

Module Qzec4.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77 Qzd68 Qze94 Qze83 Qze95 Qz903 Qzded Qze99 Qze88.
Import Qzea1 Qzeb8 Qzea8 Qz4c6.
Import Qzea7.
Theorem delegated_message_code_words_with_older input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory post a=memory warmed a) /\
(forall a,older_witness_word start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) D Sys Active (reached_trans _ _ _ _ _ _ At Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as(End & Keep & Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.

Theorem delegated_message_code_words input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory post a=memory warmed a.
Proof.
intros D start Sys At Warm U P Time base owns G Order Floor Key Align Room Run.
destruct(delegated_message_code_words_with_older input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first
D Sys At Warm U P Time G Order Floor Key Align Room Run)as(post & last & Visit & Return & Frame & Ready & Keep & _).
exists post,last;exact(conj Visit(conj Return(conj Frame(conj Ready Keep)))).
Qed.
End Qzec4.

Module Qzec5.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77 Qzd68 Qze94 Qze83 Qze95 Qz903 Qzded Qze88.
Import Qz4c6 Qzdd2 Qz46 Qz2e4 Qze89 Qze9a Qze9c Qze9e Qzea0 Qze99 Qzea1 Qz4ab Qze5 Qze7a Qze81 Qzdd5.
Import Qzebf Qzebe.
Import Qz6de Qzdfc Qzd8a Qzec1 Qzec3 Qzec4 Qze92 Qzea8 Qza4.
Theorem delegation_guard_fields input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 112)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 136=gas_cell gate msg 136 /\gas_cell ended child 112=gas_cell gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(final_dispatch_link en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_words copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i [104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_link en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a [->| ->];apply Wcopy;[left;lia|right;change(w2n heap_limit)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n heap_limit)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:dispatch_recipient_word en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:framed_table_word owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc (or_introl Reg)(forget_recipient_order en msg a O)))).
change(memory(state_frame end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed (proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qzec5.

Module Qzec6.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzd77 Qzd68 Qze94 Qze83 Qze95 Qz903 Qzded Qze88.
Import Qz4c6 Qzdd2 Qz46 Qz2e4 Qze89 Qze9a Qze9c Qze9e Qzea0 Qze99 Qzea1 Qz4ab Qze5 Qze7a Qze81.
Import Qzea2 Qzeb8 Qzea8 Qze8f Qzdd4 Qze77 Qzdd5 Qze7f Qz352 Qz4c8 Qze80 Qze7e Qz6de.
Import Qzec0 Qzec5.
Theorem system_dispatch_startup_words input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
dispatch_order en(child+n2w 112)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended child 112=panSem.Word msg /\gas_cell ended msg 136=gas_cell en msg 136 /\(gas_cell ended msg 168=panSem.Word(n2w 1) \/gas_cell ended msg 104=gas_cell en msg 104).
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(delegation_guard_fields input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor OrdLink Handle R)as(Flag & Child).
destruct(delegation_guard_startup input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor Handle R)as[Disabled|Same].
all:change(gas_cell(state_frame ended)child 112=panSem.Word msg /\gas_cell(state_frame ended)msg 136=gas_cell en msg 136 /\(gas_cell(state_frame ended)msg 168=panSem.Word(n2w 1) \/gas_cell(state_frame ended)msg 104=gas_cell en msg 104));rewrite Final,Exit,Z;change(gas_cell z child 112=panSem.Word msg /\gas_cell z msg 136=gas_cell en msg 136 /\(gas_cell z msg 168=panSem.Word(n2w 1) \/gas_cell z msg 104=gas_cell en msg 104)).
all:rewrite Child,Flag;split;[unfold gas_cell;rewrite Obs;[exact(proj2 Link)|right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink]]|split;[unfold gas_cell;apply Obs;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|]].
- left;exact Disabled.
- right;pose proof G as(h & _o & _f & _w & _ & _ & Hi & _ & _ & _ & Room & Top' & _).
unfold gas_cell;rewrite Same;[apply Obs;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia| | |].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n heap_limit)with scratchStart in Hi;lia.
+ intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
+ intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
Qed.
End Qzec6.

Module Qzec7.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qz5f5 Qzd86 Qz4ce Qz3a5 Qz5fa.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz9df Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qze8e Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qz2ff Qzd8a.
Import Qzec6.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
End Qzec7.

Module Qzec8.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.




Import Qz6cb.

Import Qzd8d Qz6de Qz984.
Import Qze80 Qzafd Qz4d6.


Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Import Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2.
Import Qz2f1 Qz2f3.
Import Qz22 Qz1a2.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import Qz4c6 Qz4c7 Qz4c5.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6.
Import Qz5e7 Qz5e8.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6c9 Qz6ce Qz6cf Qz6d0 Qz6cd.
Import Qz6cc Qz6d8 Qz6d1 Qz6db Qz6dd Qz5f.
Import Qz4ff Qz484 Qz482 Qz481.
Import Qz60f Qz5f2 Qz9e0 Qz2ac Qz4ac Qz1ad Qz52.
Import Qzeaa Qz4ab Qz39b Qzdcc Qzdca.
Import Qz31c Qz322 Qz2a0 Qz321 Qz191 Qz6d7 Qz334 Qz9d6 Qzeab Qzd14 Qzeac Qz390 Qz2c8 Qz469 Qz1a3.
Import Qz162 Qz1c8 Qz4b Qzde8 Qzd6b Qzdf8 Qz73e Qz46c Qzd8a.
Theorem preparation_record_bounds input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start preparation s ->lower<=clock s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=dimword 64.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
destruct(heap_message_record_layout op z parent(n2w 0)msg ret (path_mapped _ _ _ _ M Open) Arena Ext Ev Cur K Arg Run)as(ch & rec & _ & _ & R & Gap & (Room & _) & _ & Low & _).
exists rec;rewrite(f_equal (@globals _ _) End:globals s=globals z);split;[exact R|split;lia].
Qed.

Theorem snapshot_launch_tables input ctxt s0 k lower s u bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
globals u=globals s /\active_message_tables u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U P Site Time Path Group.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_preparation_origin start s C Site)as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached Qz1d.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D U P At ltac:(lia))as(rec & Cur & Floor & Room).
pose proof(normal_preparation_keys en s (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & E & Data).
destruct(snapshot_effect s last rec (path_code _ _ C _ _ Site) Key E)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence;split;[exact Gl|].
pose proof Group as(hp & old & fresh & warm & Hp & Al & Hi & _).
apply(message_tables_frame s u bs pl rows n bo arr tx log builder msg fence first hp hp Group Hp).
- unfold heap_ptr_at in *;now rewrite Gl.
- exact Al.
- split;[lia|exact Hi].
- now rewrite Gl.
- now rewrite Gl.
- exact(reached_domain _ _ _ _ (path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))).
- exact(Qzdf8.reached_byte_order _ _ _ _ (path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))).
- intros a Bound;rewrite <-Mt;apply Keep;intro Eq;subst a.
rewrite frame_slot_offset in Bound by lia;change(w2n heap_limit)with scratchStart in Hi;lia.
Qed.
End Qzec8.

Module Qzec9.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.




Import Qz6cb.

Import Qzd8d Qz6de Qz984.
Import Qze80 Qzafd Qz4d6.


Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Import Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2.
Import Qz2f1 Qz2f3.
Import Qz22 Qz1a2.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz4ad Qz4c2.
Import Qz4c6 Qz4c7 Qz4c5.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6.
Import Qz5e7 Qz5e8.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6c9 Qz6ce Qz6cf Qz6d0 Qz6cd.
Import Qz6cc Qz6d8 Qz6d1 Qz6db Qz6dd Qz5f.
Import Qz4ff Qz484 Qz482 Qz481.
Import Qz60f Qz5f2 Qz2ac Qz4ac Qz1ad Qz52.
Import Qzeaa Qz4ab Qz39b Qzdcc Qzdca.
Import Qz31c Qz322 Qz2a0 Qz321 Qz191 Qz334 Qz9d6 Qzeab Qzd14 Qzeac Qz390 Qz2c8 Qz1a3.
Import Qz162 Qz1c8 Qz4b Qzde8 Qzd6b Qzdf8 Qz73e Qz46c Qzd8a.
Import Qz4b9 Qz4d Qzec8 Qze5 Qz6d7 Qz9e0 Qz46 Qz2b4 Qz469.
Theorem preparation_record_layout input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start preparation s ->lower<=clock s ->
exists child rec,active_child s child /\frame_record child /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:frame_arena op)by(exists fp,sp;auto 7).
destruct(open_returns_record op z ret (path_code _ _ (proj1 M) _ _ Open) A Run)as(c & Ret & Fr).
destruct(heap_message_record_layout op z parent(n2w 0)msg ret (path_mapped _ _ _ _ M Open) Arena Ext Ev Cur K Arg Run)as(ch & rec & Ret' & Ev' & Rc & Gap & _ & _ & Low & _).
rewrite Ret in Ret';injection Ret' as <-.
exists c,rec;unfold active_child;rewrite(f_equal (@globals _ _) End:globals s=globals z);auto.
Qed.

Theorem initialized_launch_record input ctxt s0 k lower u child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_launch_tail u ->lower<=clock u ->active_child u child ->
exists rec,frame_record child /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child.
Proof.
intros D start U P Site Time Ev.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_snapshot start u C Site)as(post & z & T & Ready & Store & Eq & _).
destruct(timed_preparation_origin start post C Ready)as(x & en & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(At:reached Qz1d.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(preparation_record_layout input ctxt s0 k lower en D U P At ltac:(lia))as(c & rec & E & Fr & R & Low & Gap).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
pose proof(f_equal snd Eq:globals z=globals post)as Gz.
pose proof(normal_preparation_keys en post(path_code _ _ C _ _ At)Run)as Keys.
unfold active_child in Ev,E;rewrite G,Gz,Keys in Ev by auto;rewrite E in Ev;injection Ev as <-.
exists rec;rewrite G,Gz,Keys by auto;auto.
Qed.
End Qzec9.

Module Qzeca.
Import Qze77.
Import Qzd6b.
Import Qz9df Qz2a3 Qz5f5.
Import Qze70 Qzced.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze78 Qzd5c Qzd46 Qzce6 Qzce4 Qzcdb.
Import Qz4b9 Qz9e0 Qz9e1 Qzdc9.

Import Qze7d Qzdd4 Qze7a Qzdfe Qzdd5 Qze7f.
Import Qze89.
Import Qz2a3.
Import Qzd95.
Import Qzec7 Qzec9 Qz469 Qz322 Qzec8 Qze5 Qzd8a Qz2c8.
Theorem snapshot_startup_fields {F}(prior post u:state 64 F) child msg rec:
code post=guest_table ->globals u=globals post ->frame_record child ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n msg+176<=scratchStart ->
caller_path(before_call "frame_start") process_launch_tail u prepared post ->
dispatch_startup_fields prior post child msg ->dispatch_startup_fields prior u child msg.
Proof.
intros C G Fr Cur Low Gap Size Path (Link & Flag & Code).
rewrite G in Cur;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect post last rec C Cur Snap)as(_ & Keep);injection Same as Mt _.
assert(Upper:w2n child+280<=dimword 64)by(destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Msg:forall i,i<=168 ->gas_cell u msg i=gas_cell post msg i).
{ intros i I;unfold gas_cell;rewrite <-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia. }
assert(K:gas_cell u child 112=gas_cell post child 112).
{ unfold gas_cell;rewrite <-Mt;apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia. }
unfold dispatch_startup_fields;rewrite K,!Msg by lia;auto.
Qed.
End Qzeca.

Module Qzecb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qz2ee Qz11e Qz51 Qz3e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition transfer_value:=panLang.Load(Comb [One;One;One;One])(increment(strlit "msg")(n2w 56)):exp 64.
Definition transfer_guard:=match prologue_prefix with If g _ _=>g|_=>Const(n2w 0) end.
Lemma zero_test_run {F}(s:state 64 F):
FLOOKUP(locals s)(strlit "a")=Some zero_value ->
evaluate(function_body guestFn_u256_is_zero,s)=(Some(panSem.Return(ValWord(n2w 1))),empty_locals s).
Proof.
intro V;unfold function_body;cbn [guestFn_u256_is_zero body].
lazymatch goal with |-evaluate(Seq (If ?g _ _) _,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn [eval extra.OPT_MMAP];rewrite !V;reflexivity)end.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G.

rewrite(evaluate_eqn(panLang.Return _));reflexivity.
Qed.
Theorem zero_value_transfer_prefix {F}(s:state 64 F):
code s=guest_table ->eval s transfer_guard=Some(ValWord(n2w 1)) ->
eval s transfer_value=Some zero_value ->
exists t,evaluate(prologue_prefix,s)=((if clock s=?0 then Some TimeOut else None),t) /\
memory_globals t=memory_globals s.
Proof.
intros C G V.
rewrite evaluate_eqn;cbn [prologue_prefix prologue function_body guestFn_frame_prologue body evaluate_body].
change (eval s _) with (eval s transfer_guard);rewrite G;cbn [word_cmp ValWord].
rewrite (evaluate_eqn(Dec _ _ _ _));cbn [evaluate_body];unfold transfer_value,increment in V;rewrite V.
assert(Shape:bool_decide(Comb [One;One;One;One]=shape_of zero_value)=true)by(apply bool_decide_spec;reflexivity).
rewrite Shape;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true;cbn iota.
rewrite(evaluate_eqn(DecCall _ _ _ _ _));cbn [evaluate_body extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"))as[_|Bad];[|contradiction];cbn [option.OPTION_BIND].
unfold lookup_code;cbn [code set_var set_locals];rewrite C.
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
rewrite Fn;cbn [option.OPTION_BIND].
lazymatch goal with |-context[if ?test then Some (function_body guestFn_u256_is_zero,_) else None]=>assert(H:test=true)by(apply andb_true_iff;split;[reflexivity|apply bool_decide_spec;repeat constructor]);rewrite H end.
cbn[set_var set_locals clock];destruct(clock s=?0);[eexists;split;reflexivity|];cbn iota;rewrite ?fix_clock_evaluate.
lazymatch goal with |-context[evaluate(function_body guestFn_u256_is_zero,?en)]=>rewrite(zero_test_run en eq_refl)end.
cbn iota;rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(OneShape:bool_decide(shape_of(ValWord(n2w 1:word 64))=One)=true)by(apply bool_decide_spec;reflexivity).
rewrite OneShape;destruct(decide(strlit "z"=strlit "z"))as[_|Bad];[|contradiction].
cbn [ValWord word_cmp];rewrite(evaluate_eqn panLang.Skip);eexists;split;reflexivity.
Qed.
End Qzecb.

Module Qzecc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Qzecb Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qz2ee Qz11e Qz51 Qz3e Qz1c1 Qzaef Qz17 Qzdb Qzaee Qz2b9 Qz2b4 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition quiet_transfer {F}(s:state 64 F) msg:=
exists flag,gas_cell s msg 136=panSem.Word flag /\
(flag=n2w 0 \/mem_load (Comb [One;One;One;One]) (msg+n2w 56)%w (memaddrs s)(memory s)(structs s)=Some zero_value).
Lemma quiet_transfer_prefix {F}(s:state 64 F) msg:
code s=guest_table ->memaddrs s(msg+n2w 136)%w ->quiet_transfer s msg ->
exists r t,evaluate(prologue_prefix,prologue_entry s msg)=(r,t) /\
(r=None \/r=Some TimeOut) /\memory_globals t=memory_globals s.
Proof.
intros C D (flag & Cell & Choice).
destruct(classical_dec(flag=n2w 0))as[->|Nz].
- exists None,(prologue_entry s msg);split;[exact(no_transfer_prefix s msg D Cell)|auto].
- destruct Choice as[Bad|Value];[contradiction|].
set(st:=prologue_entry s msg).
pose proof(read_stored_scalar st _ _ flag (increment_eval st (strlit "msg") msg (n2w 136) eq_refl) D Cell)as Read.
assert(G:eval st transfer_guard=Some(ValWord(n2w 1))).
{ change(match eval st (panLang.Load One(increment(strlit "msg")(n2w 136)))with
|Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 1:word 64))).
rewrite Read;cbn [ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
assert(V:eval st transfer_value=Some zero_value).
{ unfold transfer_value;cbn [eval];rewrite(increment_eval st (strlit "msg")msg(n2w 56)eq_refl);exact Value. }
destruct(zero_value_transfer_prefix st C G V)as(t & E & Mem).
eexists _,t;split;[exact E|split;[destruct(clock st=?0);auto|exact Mem]].
Qed.
Theorem quiet_prologue_dispatch {F}(s t:state 64 F) ev msg r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->r<>Some Error ->
evaluate(prologue,s)=(r,t) ->
(r=Some TimeOut /\memory_globals t=memory_globals s) \/ exists mid last,evaluate(prologue_prefix,prologue_entry s msg)=(None,mid) /\
has_word mid(strlit "msg")msg /\memory_globals mid=memory_globals s /\
evaluate(prologue_dispatch,mid)=(r,last) /\memory_globals t=memory_globals last.
Proof.
intros C Ev Ptr Quiet Good E.
destruct(prologue_domains s t ev msg r Ev Ptr E Good)as(D & T).
destruct(quiet_transfer_prefix s msg C T Quiet)as(out & mid & Prefix & Choice & Same).
pose proof(prologue_loads_message s ev msg Ev D Ptr)as Read.
rewrite evaluate_eqn in E;cbn [prologue function_body guestFn_frame_prologue body evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold gas_load,gas_addr in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq prologue_prefix prologue_dispatch,prologue_entry s msg)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate,Prefix in E.
destruct Choice as[->| ->];[right|left;injection E as <- <-;auto].
destruct(evaluate(prologue_dispatch,mid))as[o last]eqn:Run;injection E as -> <-.
exists mid,last;split;[exact Prefix|split;[|auto]].
exact(framed_sound (strlit "msg") prologue_prefix eq_refl _ _ _ Prefix Logic.I).
Qed.
Theorem quiet_missed_prologue_memory {F}(s t:state 64 F) ev msg addr r:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 112=panSem.Word msg ->
quiet_transfer s msg ->gas_cell s msg 104=panSem.Word addr ->(addr=n2w 0 \/ index_misses s addr) ->
r<>Some Error ->evaluate(prologue,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Ev Ptr Quiet Code Miss Good Run.
destruct(quiet_prologue_dispatch s t ev msg r (proj1 M) Ev Ptr Quiet Good Run)
as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)];[exact Same|].
assert(Mem:memory mid=memory s)by exact(f_equal fst Same).
assert(Ca:gas_cell mid msg 104=panSem.Word addr)by(unfold gas_cell;rewrite Mem;exact Code).
rewrite End,<-Same;destruct Miss as[->|Miss].
- exact(no_code_dispatch_memory mid last msg r Msg Ca Dispatch).
- apply(missed_dispatch_memory mid last msg addr r (mapped_preserved _ _ _ _ Prefix M) Msg Ca);[|exact Dispatch].
intros en final v Data;exact(Miss en final v(eq_trans Data Same)).
Qed.
End Qzecc.

Module Qzecd.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2e4 Qz2cd.
Lemma zero_address_dispatch {F} (s t:state 64 F) msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word(n2w 0) ->
evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s /\ (r=Some Error \/r=Some(panSem.Return(ValWord(n2w 0)))).
Proof.
intros Msg Zero Run.
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in Run;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in Run;injection Run as <- <-;auto. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Zero) as Read;unfold Qz1.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st) in Run;rewrite(evaluate_eqn(Seq x y)) in Run end.
cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body eval] in Run.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord(n2w 0:word 64))) in Run.
cbn in Run.
repeat first [rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run
|rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run
|rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run].
destruct(_<=?_) in Run;injection Run as <- <-;auto.
Qed.
Import Qz2ef Qz2ed Qz2df.
Theorem frame_start_done_path {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\memory_globals before=memory_globals z /\FLOOKUP(locals before)(strlit "done")=Some v) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st) in B2 end.
cbn [evaluate_body extra.OPT_MMAP] in B2;unfold lookup_code in B2;cbn [set_var set_locals code] in B2.
assert(Fn:FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One))) by (vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0) in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;split;[exact Run|split;[reflexivity|unfold set_kvar;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]|auto]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.
Lemma zero_done_tail {F}(s t:state 64 F) ret:has_word s(strlit "done")(n2w 0) ->
evaluate(startup_tail,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros Done E;cbv[startup_tail function_body guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite Done in E;cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;
cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;injection E as _ <-;reflexivity.
Qed.
End Qzecd.

Module Qzece.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2e4 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz4df.
Import Qzaef Qz107 Qz480 Qz135 Qzecd.
Lemma nonthrowing_index {F}(s t:state 64 F) tag err:code s=guest_table ->
evaluate(function_body guestFn_precompile_index,s)<>(Some(Exception tag err),t).
Proof.
intros C E.
lazymatch type of E with evaluate(?body,s)=_=>let form:=eval cbv [function_body guestFn_precompile_index panLang.body] in body in change body with form in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|discriminate E].
unfold lookup_code in E;rewrite C,zero_lookup_args in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(zero_bytes,_))as[[res|]u]eqn:Call in E;[destruct res|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[o z]eqn:Tail in E;injection E as -> _;exact(nonthrowing_loop_sound(q,st)eq_refl tag err z Tail)end.
- injection E as -> -> <-;lazymatch type of Call with evaluate(?x)=_=>exact(nonthrowing_loop_sound x eq_refl tag err _ Call)end.
Qed.
Definition lookup_falls_through(r:option(result 64)):=match r with
|Some(panSem.Return _)|Some(Exception _ _)=>False|_=>True end.
Lemma missed_lookup_outcome {F} (s t:state 64 F) addr r:
mapped s ->has_word s(strlit "ca")addr ->index_misses s addr ->
evaluate(lookup_branch,s)=(r,t) ->lookup_falls_through r.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval] in E.
rewrite Ca in E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite(proj1 M),index_declaration in E.
destruct(_ && _)%bool in E;[|injection E as <- _;exact Logic.I].
destruct(clock s=?0) in E;[injection E as <- _;exact Logic.I|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry)) as [out last] eqn:Run in E.
destruct out as [res|];[destruct res|];try solve[injection E as <- _;exact Logic.I].
- rewrite(Miss entry last v eq_refl eq_refl Run) in E.
destruct(_ && _)%bool in E;[|injection E as <- _;exact Logic.I].
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
lazymatch type of E with context[FLOOKUP (locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi")) with (Some(ValWord(n2w 0:word 64))) in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;injection E as <- _;exact Logic.I.
- exfalso;eapply nonthrowing_index;[exact(proj1 M:code entry=guest_table)|exact Run].
Qed.
End Qzece.

Module Qzecf.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2e4 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz4df.
Import Qzece Qzaef Qzecd Qzecc.
Definition ordinary_dispatch_exit(r:option(result 64)):=match r with
|Some(panSem.Return v)=>v=ValWord(n2w 0)|Some(Exception _ _)=>False|_=>True end.
Lemma missed_dispatch_exit {F} (s t:state 64 F) msg addr r:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
index_misses s addr ->evaluate(prologue_dispatch,s)=(r,t) ->ordinary_dispatch_exit r.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0)) as [->|Nz].
{ destruct(proj2(zero_address_dispatch s t msg r Msg Ca E))as[->| ->];exact Logic.I || reflexivity. }
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in E;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in E;injection E as <- _;exact Logic.I. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca) as Read;unfold Qz1.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st) in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord addr)) in E.
assert(Guard:bool_decide(addr=n2w 0)=false) by (destruct(bool_decide(addr=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn [word_cmp ValWord] in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry)) as [o u] eqn:P in E.
pose proof(missed_lookup_outcome entry u addr o M eq_refl Miss P) as Choice.
destruct o as[res|].
- injection E as <- _;destruct res;exact Logic.I || contradiction.
- change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn lookup_suffix)in E;cbn [lookup_suffix prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as <- _;reflexivity || exact Logic.I.
Qed.
Definition quiet_start_case {F}(s:state 64 F) msg:=
quiet_transfer s msg /\exists addr,gas_cell s msg 104=panSem.Word addr /\(addr=n2w 0 \/index_misses s addr).


Theorem quiet_start_memory {F}(s t:state 64 F) child msg addr ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=panSem.Word msg ->
quiet_transfer s msg ->gas_cell s msg 104=panSem.Word addr ->(addr=n2w 0 \/index_misses s addr) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros M Ev Ptr Quiet Code Miss Run.
destruct(frame_start_done_path s t ret (proj1 M) Run)as(en & z & before & last & Frame & Ce & Path & Tail & End).
assert(Data:memory_globals en=memory_globals s)by exact(f_equal (@memory_globals F) Frame).
assert(Map:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
assert(V:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(P:gas_cell en child 112=panSem.Word msg)by(change(gas_cell(state_frame en) child 112=panSem.Word msg);rewrite Frame;exact Ptr).
assert(Q:quiet_transfer en msg)by(change(quiet_transfer(state_frame en)msg);rewrite Frame;exact Quiet).
assert(Ca:gas_cell en msg 104=panSem.Word addr)by(change(gas_cell(state_frame en) msg 104=panSem.Word addr);rewrite Frame;exact Code).
assert(H:forall r,r<>Some Error ->evaluate(prologue,en)=(r,z) ->memory_globals z=memory_globals s /\ordinary_dispatch_exit r).
{ intros r Good Body;destruct(quiet_prologue_dispatch en z child msg r Ce V P Q Good Body)
as[(-> & Pure)|(mid & out & Pre & Msg & Pure & Dispatch & Post)].
- split;[exact(eq_trans Pure Data)|exact Logic.I].
- assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Pre Map).
assert(Mem:memory mid=memory en)by exact(f_equal fst Pure).
assert(Z:gas_cell mid msg 104=panSem.Word addr)by(unfold gas_cell;rewrite Mem;exact Ca).
destruct Miss as[->|Miss].
+ destruct(zero_address_dispatch mid out msg r Msg Z Dispatch)as(Keep & Choice).
split;[exact(eq_trans Post(eq_trans Keep(eq_trans Pure Data)))|destruct Choice as[->| ->];exact Logic.I || reflexivity].
+ assert(MissMid:index_misses mid addr)by(intros entry final v Same;apply(Miss entry final v(eq_trans Same(eq_trans Pure Data)))).
split;[exact(eq_trans Post(eq_trans(missed_dispatch_memory mid out msg addr r Mid Msg Z MissMid Dispatch)(eq_trans Pure Data)))|exact(missed_dispatch_exit mid out msg addr r Mid Msg Z MissMid Dispatch)]. }
destruct Path as[(v & B & Same & Done)|(err & handler & B & _)].
- destruct(H (Some(panSem.Return v)) ltac:(discriminate) B)as(Pure & Ret);change(v=ValWord(n2w 0))in Ret;subst v.
exact(eq_trans End(eq_trans(zero_done_tail before last ret Done Tail)(eq_trans Same Pure))).
- exact(False_rect _ (proj2(H (Some(Exception(strlit "EvmErr")err)) ltac:(discriminate) B))).
Qed.
End Qzecf.

Module Qzed0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qze5 Qz4c.
Local Opaque guestAst guest_table evaluate.
Import Qz94f Qzd8e Qzaf0 ProtectedGlobal Qz2f5 Qzecc Qzecf Qz1 Qz2ff Qz4b Qz162 Qzde8 Qzd6b Qz7f Qz17.
Import Parameters.

Definition startup_table_keys:=map strlit ["bs";"ts";"heap_ptr"].
Example handler_table_keys:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)startup_table_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma exception_frame_keys {F}(s t:state 64 F) ev rec err rv keys:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)keys=true ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside ev rec a ->memory t a=memory s a).
Proof.
intros Checked M [empty Empty] Ev Rec Frame Sep Err Run.
assert(Room:w2n ev+280<=dimword 64) by(destruct Frame as (_ & R & _);change(w2n ev+280<=2965299200) in R;change(dimword 64) with 18446744073709551616;lia).
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
split.
- intros k H;rewrite forallb_forall in Checked;exact(full_globals_sound k _ (preserves_key_sound k 5) exception_fn (Checked k H) s t _ (proj1 M) Run).
- exact(handler_writes_only s t ev rec empty err reg spill spent rv (proj1 M) Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run).
Qed.
Lemma exception_table_frame {F}(s t:state 64 F) ev rec err rv:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside ev rec a ->memory t a=memory s a).
Proof. exact(exception_frame_keys s t ev rec err rv startup_table_keys handler_table_keys). Qed.
Import Qz4df Qzaef Qz1bf Qz25d Qzaee Qzd8e Qz2ee.
Lemma quiet_prologue_data {F}(s entry z:state 64 F) child r:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->quiet_system_message s child ->
state_frame entry=state_frame s ->r<>Some Error ->evaluate(prologue,entry)=(r,z) ->memory_globals z=memory_globals s.
Proof.
intros M Ev (msg & addr & Ptr & Transfer & Code & Miss) Eq Good Body.
pose proof(f_equal (@memory_globals F) Eq) as Mem;change(memory_globals entry=memory_globals s) in Mem.
assert(G:globals entry=globals s) by exact(f_equal snd Mem).
assert(MemEq:memory entry=memory s) by exact(f_equal fst Mem).
assert(V:FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child)) by(rewrite G;exact Ev).
assert(P:gas_cell entry child 112=panSem.Word msg) by(unfold gas_cell;rewrite MemEq;exact Ptr).
destruct(prologue_domains entry z child msg r V P Body Good) as (D & A).
assert(T:gas_cell entry msg 136=panSem.Word(n2w 0)) by(unfold gas_cell;rewrite MemEq;exact Transfer).
destruct(ordinary_prologue_dispatch entry z child msg r V D P A T Body) as (last & Dispatch & End).
assert(Z:gas_cell (prologue_entry entry msg) msg 104=panSem.Word addr) by(change(memory entry (msg+n2w 104)%w=panSem.Word addr);rewrite MemEq;exact Code).
assert(Map:mapped(prologue_entry entry msg)) by(change(mapped(state_frame entry));rewrite Eq;exact M).
assert(Last:memory_globals last=memory_globals(prologue_entry entry msg)).
{ destruct Miss as [->|[Miss|Flag]].
- exact(no_code_dispatch_memory (prologue_entry entry msg) last msg r eq_refl Z Dispatch).
- apply(guarded_dispatch_memory (prologue_entry entry msg) last msg addr r Map eq_refl Z);[left|exact Dispatch].
intros u fin rv Data;apply(Miss u fin rv(eq_trans Data Eq)).
- apply(guarded_dispatch_memory (prologue_entry entry msg) last msg addr r Map eq_refl Z);[right|exact Dispatch].
unfold gas_cell in *;change(memory entry(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite MemEq;exact Flag. }
exact(eq_trans End(eq_trans Last Mem)).
Qed.

Theorem quiet_start_keys {F}(s t:state 64 F) child rec ret keys:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)keys=true ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside child rec a ->memory t a=memory s a).
Proof.
intros Checked M Empty Ev Cur Fr Gap Quiet Run.
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
(forall k,List.In k keys ->FLOOKUP(globals before)k=FLOOKUP(globals s)k) /\
forall a,handler_outside child rec a ->memory before a=memory s a).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z child (Some(panSem.Return v)) M Ev Quiet Entry ltac:(discriminate) Body))as Same.
injection Same as Mt Gt;rewrite Mt,Gt;auto.
- pose proof(quiet_prologue_data s en z child (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Quiet Entry ltac:(discriminate) Body)as Same.
destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst) Same)as St;pose proof(f_equal fst St:memory st=memory s)as Mt;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(Em:empty_word st)by(unfold empty_word in *;now rewrite Gt).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(exception_frame_keys st u child rec err rv keys Checked Mst Em V R Fr Gap Loc Hand)as(Keys & Keep).
destruct(handler_stops_pc st u child rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
pose proof(f_equal (@memory_globals F) Res)as Before;change(memory_globals before=memory_globals u)in Before;injection Before as Bm Bg.
rewrite Bg,Bm;split;[exact Cu|split];[intros k H;rewrite(Keys k H),Gt|intros a H;rewrite(Keep a H),Mt];reflexivity. }
destruct Pre as(R & K & W);destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Writes).
injection End as Mt Gt;rewrite Mt,Gt,Gl;split;[exact K|intros a Away].
destruct Writes as[E|(_ & Safe)];[rewrite E|rewrite Safe by exact(proj2 Away)];exact(W a Away).
Qed.

Theorem quiet_start_table_words {F}(s t:state 64 F) child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,handler_outside child rec a ->memory t a=memory s a).
Proof. exact(quiet_start_keys s t child rec ret startup_table_keys handler_table_keys). Qed.

Theorem quiet_start_owns_tables {F}(s t:state 64 F) child rec ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q G Run.
destruct(quiet_start_table_words s t child rec ret M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
apply(message_tables_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp G Hp);try assumption.
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp.
- lia.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Hi;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzed0.

Module Qzed1.
Import Qze77.
Import Qzd6b.
Import Qz9df Qz2a3 Qz5f5.
Import Qze70 Qzced.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze78 Qzd5c Qzd46 Qzce6 Qzce4 Qzcdb.
Import Qz4b9 Qz9e0 Qz9e1 Qzdc9.

Import Qze7d Qzdd4 Qze7a Qzdd5 Qze7f.
Import Qze89.

Import Qzec8 Qzd95.
Import Qz2b2 Qzed0 Qzec9 Qzd8e Qz684 Qz46 Qz322 Qz2a3 Qz2ef Qz2b4 Qz2f0 Qzdfe Qzd8a.
Theorem launch_driver_table_path input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_launch_tail s ->lower<=clock s ->active_child s child ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached process_launch_tail s (function_body guestFn_frame_start)en /\state_frame en=state_frame s /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail s driver head /\state_frame head=state_frame mid /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
(quiet_system_message s child ->active_message_tables head bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start U P Site Time Ev G Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower s child D U P Site Time Ev)as(rec & Fr & Cur & Floor & Gap).
destruct(returning_sequence start_call driver_tail s t _ eq_refl Run)as(next & Call & Tail).
destruct(returning_local_call s next None _ _ Call)as(p & ls & sh & rv & mid & Ent & Body & End & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:reached process_launch_tail s (function_body guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached process_launch_tail s driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:state_frame t=state_frame back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet;change(active_message_tables(state_frame head)bs pl rows n bo arr tx log builder msg fence first);change(state_frame head)with(state_frame next);rewrite End.
assert(Empty:empty_word en)by(exact(installed_frame_words input ctxt s0 k Qz1d.entry_call (function_body guestFn_frame_start)en(strlit "evm_empty") D (reached_trans _ _ _ _ _ _ Site Ren) ltac:(cbn;auto))).
exact(quiet_start_owns_tables en mid child rec rv bs pl rows n bo arr tx log builder msg fence first Ms Empty Ev Cur Fr Floor Gap Quiet G Body).
Qed.
End Qzed1.

Module Qzed2.
Import Qz334.
Import Qze77.
Import Qzd6b.
Import Qz9df Qz2a3 Qz5f5.
Import Qze70 Qzced.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze78 Qzd5c Qzd46 Qzce6 Qzce4 Qzcdb.
Import Qz4b9 Qz9e0 Qz9e1 Qzdc9.

Import Qze7d Qzdd4 Qze7a Qzdfe Qzdd5 Qze7f.
Import Qze89.
Import Qz2a3.
Import Qzec7 Qzec9 Qzeca Qzec8 Qz322 Qzd95 Qzaf0 Qzd8e Qzed1 Qz183.
Import Qz2e4 Qz2d9 Qze5 Qzd8c Qz2da Qz4ab Qz2b2 Qz1c1 Qzde9 Qz2f5 Qzd8a.
Lemma exception_table_frame {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k (List.map strlit ["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(frame_message_tables s t bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor.
- exact Hp.
- unfold heap_ptr_at;rewrite Keys by(left;reflexivity);exact Hp.
- exact Al.
- lia.
- apply Keys;right;left;reflexivity.
- apply Keys;right;right;left;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros a Bound;assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:handler_outside ev rec a).
{ change(w2n heap_limit)with scratchStart in Hi;destruct Fr as(Lo & Top & _);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(mapped_handler_cell s t ev rec err rv a (memory s a) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run))).
Qed.
End Qzed2.

Module Qzed3.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz4f0.
Lemma returning_push_tail_frame {F}(s t:state 64 F) ev base sp ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(gas_load(strlit "ev")8)=Some(ValWord base) ->
has_word s(strlit "sp")sp ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(push_tail,s)=(Some(panSem.Return ret),t) ->
forall a,outside_interval(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros Ev Base Sp Room Width Run a Gap Slot.
assert(A:=push_slot_address s base sp Base Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply frame_slot_offset;lia).
rewrite push_tail_shape in Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Tail).
destruct(bounded_store_effect push_address (Var Local(strlit "v")) s u None _ 32 A ltac:(lia) ltac:(intros v V;pose proof(Width v V);lia) Put)as(G & Write).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & _).
assert(SpU:has_word u(strlit "sp")sp)by(unfold has_word;rewrite Loc;exact Sp).
assert(EvU:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(return_after_store _ _ _ _ _ _ Tail)as(z & Inc & End).
destruct(stored_word u z _ _ _ _ (gas_address_eval u _ ev 16 EvU)
(Qz1.increment_eval u _ sp (n2w 1) SpU) Inc)as(_ & _ & Fr).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
change(memory z a=memory s a);rewrite(Fr a Slot);apply Write;rewrite Addr;exact Gap.
Qed.
Theorem returning_stack_push_frame {F}(s t:state 64 F) ev base capacity sp ret:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n sp+32<dimword 64 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
forall a,outside_interval(w2n base+32*w2n sp)32 a ->a<>(ev+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Frame Ev Base Sp Cap Room Limit Bound Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp (Some(panSem.Return ret)) (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity (Some(panSem.Return ret)) (frame_slot_read x ev 232 capacity Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true) by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite S in Body;cbn [ValWord word_cmp] in Body.
destruct(bool_decide(sp=n2w 1024)) eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity) in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
assert(LoadedValue:eval y(gas_load(strlit "ev")8)=Some(ValWord base)).
{ apply(frame_slot_read y ev 8 base Ev);[apply(scalar_frame_access s ev 8 M Frame);vm_compute;congruence|exact Base]. }
intros a Gap Slot;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
exact(returning_push_tail_frame y v ev base sp ret Ev LoadedValue S Bound Wid Body a Gap Slot).
Qed.
End Qzed3.

Module Qzed4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb Qzdb Qz46.


Lemma scratch_frame_slot_disjoint ev i a:frame_record ev ->i<280 ->w2n a<scratchStart ->a<>(ev+n2w i)%w.
Proof.
intros(L & H & _) I Low E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Example push_table_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(function_body guestFn_stack_push))table_global_keys=true.
Proof. vm_compute;reflexivity. Qed.
End Qzed4.

Module Qzed5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qz464 Qz51 Qz52 Qz466 Qz461 Qz460 Qz45f Qz45b Qzdf8 Qzdfe Qz31f Qz2ff Qz19d.
Import Qz90 Qzc.
Lemma selected_opcode_reached {F}(root:prog 64)(start s:state 64 F) op:
has_word s(strlit "op")op ->forall p depth leaf,dispatch_route op p=Some(depth,Some leaf) ->
reached root start p s ->reached root start leaf s.
Proof.
intros Arg p;induction p;intros depth leaf R At;cbn[dispatch_route]in R;try discriminate R.
- destruct(call_return p1 p2)eqn:Cut;[injection R as _ <-;exact At|].
destruct(dispatch_route op p1)as[[n[q|]]|]eqn:Left;[| |discriminate R].
+ injection R as _ <-;apply(IHp1 n q eq_refl);eapply reached_child;[exact At|constructor].
+ destruct(dispatch_route op p2)as[[j[l|]]|]eqn:Right;[|discriminate R|discriminate R].
injection R as _ <-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|apply seq_right_run;exact(proj1(dispatch_route_sound _ _ _ Left s Arg))].
- destruct(dispatch_guard op e)as[b|]eqn:Test;[|discriminate R].
pose proof(dispatch_guard_sound _ _ _ s Arg Test)as Guard;destruct b.
+ destruct(dispatch_route op p1)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _ <-;apply(IHp1 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s (n2w 1) Guard)].
+ destruct(dispatch_route op p2)as[[j[l|]]|]eqn:Path;[|discriminate R|discriminate R].
injection R as _ <-;apply(IHp2 j l eq_refl);eapply reached_child;[exact At|exact(branch_run e p1 p2 s (n2w 0) Guard)].
- injection R as _ <-;exact At.
- injection R as _ <-;exact At.
Qed.
End Qzed5.

Module Qzed6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qz464 Qz51 Qz52 Qz466 Qz461 Qz460 Qz45f Qz45b Qzdf8 Qzdfe Qz31f Qz2ff Qz19d.
Import Qzdff Qzed5 Qz1a2 Qz90.
Fixpoint effect_function(boundary:funname->bool)(fuel:nat)(f:funname):bool:=
if boundary f then true else match fuel with O=>false|S n=>
match FLOOKUP guest_table f with Some(_,(body,_))=>checked_effects(effect_function boundary n)body|None=>false end end.
Definition opcode_effect_check boundary fuel op:=match dispatch_route op dispatcher with
| Some(_,Some p)=>checked_effects(effect_function boundary fuel)p|_=>false end.
Local Opaque guest_table guestAst dispatcher arithmetic_reader arithmetic_read_only invariant_check evaluate.
Section opcode_effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis M:mapped start.
Lemma checked_function_invocation fuel:forall site f args,effect_function boundary fuel f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Proof using Type*.
induction fuel as[|n IH];intros site f args Check Here;cbn[effect_function]in Check;destruct(boundary f)eqn:Action.
1,3:exact(writers site f args Action Here).
1:discriminate Check.
intros x p ls rt r t At Px Enter Run Flow;destruct(FLOOKUP guest_table f)as[[params[b sh]]|]eqn:Fn in Check;[|discriminate Check].
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Inside:reached root start b(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
apply(checked_effects_sound root start P transfer _ IH M b Check _ r t Inside (transfer x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Px) Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
Theorem checked_opcode_effects fuel op s t r:
opcode_effect_check boundary fuel op=true ->has_word s(strlit "op")op ->reached root start dispatcher s ->P s ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof using Type*.
intros Check Arg At Prior Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[j[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
pose proof(selected_opcode_reached root start s op Arg dispatcher j p R At)as Site.
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Route & _);rewrite Route in Run.
apply(checked_effects_sound root start P transfer _ (checked_function_invocation fuel) M p Check s r t Site Prior Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End opcode_effects.
End Qzed6.

Module Qzed7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Definition stack_effect f:=member_name mark_slot_helpers f || bool_decide(f=strlit "stack_pop") || bool_decide(f=strlit "stack_push").
Definition writable_stack {F}(s:state 64 F)ev:=exists base sp cap fp top,
gas_cell s ev 8=panSem.Word base /\gas_cell s ev 16=panSem.Word sp /\gas_cell s ev 232=panSem.Word cap /\w2n sp<=w2n cap /\0<w2n cap<=1024 /\
scratchStart<=w2n base /\w2n base+32*w2n cap<dimword 64 /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp /\w2n fp<=w2n top.
Lemma stack_push_entry_width {F}(s:state 64 F) args b ls rt:
code s=guest_table ->Qz7e.entry_call s(strlit "stack_push")args b ls rt ->
b=function_body guestFn_stack_push /\forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
intros C(vs & _ & L & _).
assert(D:FLOOKUP guest_table(strlit "stack_push")=Some([(strlit "v",quad_shape)],(function_body guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool eqn:Accept in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|]. apply andb_true_iff in Accept as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|? v ? tl Shape Tail];subst;inversion Tail;subst.
destruct(shape_is_quad v(eq_sym Shape))as(a & b & c & d & ->).
intros val V;injection V as <-;reflexivity.
Qed.
End Qzed7.

Module Qzed8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Definition handler_global_keys:=List.map strlit ["ev";"cur_cont";"evm_empty"].




Local Opaque dispatcher evaluate guest_table.
End Qzed8.

Module Qzed9.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Parameters.
Import Qzd8a Qzed4 Qz4ef Qz4f1 Qz4f3.
Definition scratch_heap_frame {F}(s t:state 64 F):=forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Lemma growth_install_heap {F}(s t:state 64 F)ev ns sp cap:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "ns")ns ->has_word s(strlit "sp")sp ->has_word s(strlit "ncap")cap ->
scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=dimword 64 ->evaluate(grow_install,s)=(None,t) ->scratch_heap_frame s t /\active_child t ev /\gas_cell t ev 8=panSem.Word ns /\locals t=locals s /\gas_cell t ev 232=panSem.Word cap /\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(seq_done _ _ _ _ Run)as(u & Copy & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & Base & Size).
destruct(Qz15f.copy_call_range s u (Var Local(strlit "ns")) (gas_load(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]) ns (32*w2n sp) (proj1 M) Ns (times_slot_bytes _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia) Fit Copy)as(Loc & Around).
pose proof(globals_check_sound _ copy_globals_env grow_copy eq_refl s u _ (proj1 M) Copy)as Gu.
assert(Eu:active_child u ev)by(unfold active_child;rewrite Gu;exact Ev).
assert(Nu:has_word u(strlit "ns")ns)by(unfold has_word;rewrite Loc;exact Ns).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns)) Base)as(_ & New & B).
destruct(store_keeps_bindings _ _ _ _ Base)as(Lv & Gv).
assert(Ev':active_child v ev)by(unfold active_child;now rewrite Gv,Gu).
assert(Cv:has_word v(strlit "ncap")cap)by(unfold has_word;rewrite Lv,Loc;exact Cap).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap)) Size)as(_ & NewCap & Z).
destruct(store_keeps_bindings _ _ _ _ Size)as(Lt & Gt).
split;[intros a Small;rewrite Z,B by(apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]);apply Around;left;lia|].
split;[unfold active_child;now rewrite Gt,Gv,Gu|split;[unfold gas_cell;rewrite Z;[exact New|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem growth_alloc_heap {F}(s t:state 64 F)ev sp capacity fp top:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(grow_alloc,s)=(None,t) ->scratch_heap_frame s t /\active_child t ev /\locals t=locals s /\exists base,gas_cell t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*w2n capacity<=w2n top /\gas_cell t ev 232=panSem.Word capacity /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(bind_done_state _ _ _ _ _ s t E) as (vs & b & ls & rt & val & u & z & A & L & B & Install & ->).
pose proof(times_slot_bytes _ _ _ Cap) as Bytes.
cbn [extra.OPT_MMAP] in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),scratch_lookup_sized in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64) in *.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in B end.
destruct(scratch_sized_return bytes entry u val (proj1 M) eq_refl B) as (p & low & H & Fp & Lower & Fits & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in H;rewrite Hi in H;injection H as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Fp;rewrite Lo in Fp;injection Fp as <-.
set(ns:=scratch_base bytes top) in *;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity) by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(mapped_preserved _ _ _ _ B M).
assert(Ex:active_child x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:has_word x(strlit "sp")sp /\has_word x(strlit "ncap")capacity)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(growth_install_heap x z ev ns sp capacity Map Fr Ex eq_refl (proj1 K)(proj2 K) ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt top);lia) Install)as(Copy & Active & Ptr & Loc & NewCap & Gl).
split;[|split;[exact Active|split;[unfold leave_local;cbn[locals set_locals];rewrite Loc;apply restore_single|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(leave_local s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Small;change(memory z a=memory s a);rewrite(Copy a Small);exact(f_equal(fun mem=>mem a) Mem).
Qed.
End Qzed9.

Module Qzeda.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Parameters.
Import Qzd8a Qzed4 Qz4ef Qz4f1 Qz4f3.
Import Qz4f2 Qzed9 Qz4f0 Qzed3 Qz131 Qze5f Qz2f5 Qz2b7.
Lemma growth_body_heap {F} (s t:state 64 F) ev sp cap fp top:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(grow_body,s)=(None,t) ->scratch_heap_frame s t /\active_child t ev /\locals t=locals s /\exists base,gas_cell t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*increase_capacity cap<=w2n top /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64) by(unfold size;change(dimword 64) with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul [Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn [eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite <-(n2w_w2n cap) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn [grow_body evaluate_body] in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq clamp_operand grow_alloc,x) with (o,u)=>(o,leave_local s u (strlit "ncap")) end=(None,t)) in E.
destruct(evaluate(Seq clamp_operand grow_alloc,x)) as [r u] eqn:B in E;injection E as -> <-.
destruct(seq_done _ _ _ _ B) as (y & Clamp & Alloc).
pose proof(clamp_result x y size eq_refl Fit Clamp) as Y.
set(n:=increase_capacity cap).
assert(Ncap:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,increase_capacity;change(dimword 64) with 18446744073709551616;lia]).
assert(Env:memory_globals y=memory_globals s /\ mapped y /\locals y=locals s |+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,increase_capacity;fold size;destruct(N.ltb_spec 1024 size) as [Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn [set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as (Eq & My & Loc);pose proof(f_equal snd Eq) as G;change(globals y=globals s) in G.
assert(Keys:has_word y(strlit "sp")sp /\has_word y(strlit "ncap")(n2w n))by(unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:active_child y ev)by(unfold active_child;now rewrite G).
destruct(growth_alloc_heap y u ev sp (n2w n) fp top My Fr Ey (proj1 Keys)(proj2 Keys)
ltac:(rewrite G;exact Hi) ltac:(rewrite G;exact Lo) Floor O ltac:(rewrite Ncap;unfold n,increase_capacity;lia) ltac:(rewrite Ncap;apply N.le_min_l) Alloc)as(Keep & Eu & Lu & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
split;[intros a Small;change(memory u a=memory s a);rewrite(Keep a Small);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold leave_local;cbn[set_locals locals];rewrite Lu,Loc;apply restore_single|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem grown_push_heap_and_fields {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->scratch_heap_frame s t /\(w2n top<=w2n ev ->exists base,gas_cell t ev 8=panSem.Word base /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)) /\scratchStart<=w2n base /\w2n base+32*increase_capacity cap<=w2n top /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return ret),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;pose proof(growth_test_normal y v sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test) as R.
exfalso;exact(falls_through_sound grow_body eq_refl y v _ R). }
rename Body into After.
destruct(growth_body_heap y mid ev sp cap fp top M Fr Ev (proj1 K)(proj2 K) Hi Lo Floor Ordered At Range (growth_test_normal y mid sp cap _ (proj1 K)(proj2 K) At (proj2 Range) Test))as(Keep & Em & Loc & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
assert(Sm:has_word mid(strlit "sp")sp) by(unfold has_word;rewrite Loc;apply K).
pose proof(below_limit_tail mid v sp _ Sm ltac:(lia) After) as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(mapped_preserved _ _ _ _ Test (M:mapped y))as Mm.
assert(Read:eval mid(gas_load(strlit "ev")8)=Some(ValWord ns))by(apply(frame_slot_read mid ev 8 ns Em);[apply(scalar_frame_access mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a Small;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(returning_push_tail_frame mid v ev ns sp ret Em Read Sm ltac:(unfold increase_capacity in Span;pose proof(w2n_lt top);lia) Wid Tail a)as W.
rewrite W;[exact(Keep a Small)|left;lia|exact(scratch_frame_slot_disjoint ev 16 a Fr ltac:(lia) ltac:(lia))].
- intro Top;assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
destruct(push_tail_updates_height mid v ev ns sp (n2w(increase_capacity cap)) ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia) ltac:(rewrite Sz;unfold increase_capacity;lia) Wid Tail)as(Gl & Ptr & CapV & Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold gas_cell in *;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
Theorem returning_grown_push_heap {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->scratch_heap_frame s t.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
exact(proj1(grown_push_heap_and_fields s t ev sp cap fp top ret M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E)).
Qed.
End Qzeda.

Module Qzedb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz504 Qz502 Qz150 Qz4eb Qz5f Qz2b0 Qz46.
Import Qz51 Qz4f8 Qz4f2 Qz4ed Qzed9 Qzeda Qz4f3 Qz4f1 Qz4f0 Qz4c Qz4d Qz2e4 Qz152.
Definition placed_stack {F}(s:state 64 F)ev:=exists base sp cap fp top,
gas_cell s ev 8=panSem.Word base /\gas_cell s ev 16=panSem.Word sp /\gas_cell s ev 232=panSem.Word cap /\
w2n sp<=w2n cap /\0<w2n cap<=1024 /\scratchStart<=w2n base /\w2n base+32*w2n cap<=w2n ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n fp /\w2n fp<=w2n top /\w2n top<=w2n ev.
Lemma placed_stack_writable {F}(s:state 64 F)ev:placed_stack s ev ->writable_stack s ev.
Proof.
intros(b & h & cap & fp & top & B & H & C & Size & Limit & Floor & Gap & T & Fp & Low & Order & _).
exists b,h,cap,fp,top;repeat first[assumption|split|pose proof(w2n_lt ev);lia].
Qed.
Lemma placed_stack_same_data {F}(s t:state 64 F)ev:memory_globals t=memory_globals s ->placed_stack s ev ->placed_stack t ev.
Proof.
intros E(b & h & cap & fp & top & Facts);exists b,h,cap,fp,top;unfold gas_cell in *;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);exact Facts.
Qed.
Lemma room_push_placed {F}(s t:state 64 F)ev base sp cap fp top rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->placed_stack t ev.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap)by(unfold y,x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(room_growth_skipped y sp cap (proj1 K)(proj2 K) Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(push_tail_updates_height y v ev base sp cap rv M Fr Ev Base Cap (proj1 K) Gap Room Wid (below_limit_tail y v sp _ (proj1 K) ltac:(lia) Body))as(Gl & New & Capacity & Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
exists base,(sp+n2w 1)%w,cap,fp,top;unfold gas_cell in *;rewrite Mem,Globals,Gl.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
repeat first[assumption|split|lia].
Qed.
End Qzedb.

Module Qzedc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import asm.
Import panLang.
Import Qz7f Qz4d Qz25f Qz2c0 Qz1c6 Qz1c1 Qz2c3 Qz46 Qz4c Qz44c Qzc Qz10 Qz2c4 Qz1c2 Qz250.
Import lemmas.
Import Qz159 Qz1a5 Qz3e Qz60 Qz3c Qz11.
Definition no_continuation (r:option(result 64)):=match r with None|Some(panSem.Return _)=>False|_=>True end.
Definition rejects_empty_stack (p:prog 64):=forall F(s:state 64 F),
code s=guest_table ->eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->
let '(r,t):=evaluate(p,s)in no_continuation r /\state_frame t=state_frame s.
Local Opaque guest_table evaluate.
Lemma empty_stack_pop_rejects:rejects_empty_stack(function_body guestFn_stack_pop).
Proof.
intros F s C Empty;rewrite evaluate_eqn;cbn[function_body guestFn_stack_pop body evaluate_body].
lazymatch goal with |-context[eval s ?e]=>change(eval s e)with(eval s(gas_load(strlit "ev")16))end;rewrite Empty.
destruct(bool_decide _);[|split;exact I || reflexivity].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with |-context[eval ?st ?g]=>assert(On:eval st g=Some(ValWord(n2w 1)))by reflexivity;rewrite On end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbn iota;rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body eval].
destruct(FLOOKUP _ _);[destruct(_ && _)%bool|];split;exact I || reflexivity.
Qed.
Definition starts_stack_pop(p:prog 64):=match p with DecCall _ _ f [] _=>bool_decide(f=strlit "stack_pop")|_=>false end.
Lemma starts_pop_rejects p:starts_stack_pop p=true ->rejects_empty_stack p.
Proof.
unfold starts_stack_pop;destruct p;try (intro Bad;discriminate Bad).
lazymatch goal with |-context[DecCall _ _ _ ?args _]=>destruct args as[|x xs]end;[|intro Bad;discriminate Bad].
intro Name;apply bool_decide_spec in Name;subst.
intros F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];rewrite C.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(function_body guestFn_stack_pop,?en0)]=>set(en:=en0)end;pose proof(empty_stack_pop_rejects F en C Empty)as Out.
destruct(evaluate(function_body guestFn_stack_pop,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.
Definition pop_leaf(p:prog 64):=match p with Seq(Call(Some(None,None))f _) _=>
match FLOOKUP guest_table f with Some(_,(b,_))=>starts_stack_pop b|_=>false end|_=>false end.
Lemma pop_leaf_rejects p:pop_leaf p=true ->rejects_empty_stack p.
Proof.
unfold pop_leaf;destruct p;try(intro Bad;discriminate Bad);destruct p1;try(intro Bad;discriminate Bad).
match goal with k:option(option _ * option _) |- _=>destruct k as[[[d|][h|]]|]end.
all:try solve [intro B;change(false=true)in B;discriminate B].
intro Check;cbn iota in Check.
lazymatch type of Check with context[FLOOKUP guest_table ?fn]=>destruct(FLOOKUP guest_table fn)as[[params[b rt]]|]eqn:Fn in Check end;[|discriminate Check].
intros F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I || reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(starts_pop_rejects b Check F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.
Definition pop_opcode op:=match dispatch_route op dispatcher with Some(_,Some leaf)=>pop_leaf leaf|_=>false end.
Local Opaque dispatcher.
Theorem empty_pop_dispatch {F}(s t:state 64 F) op r:
pop_opcode op=true ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
no_continuation r /\state_frame t=state_frame s.
Proof.
intros Check Arg C Empty Run;unfold pop_opcode in Check;destruct(dispatch_route op dispatcher)as[[depth[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Route & _);rewrite Route in Run.
pose proof(pop_leaf_rejects p Check F s C Empty)as Out;rewrite Run in Out;exact Out.
Qed.
End Qzedc.

Module Qzedd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Definition effect_helpers:=mark_slot_helpers++List.map strlit ["stack_pop";"stack_push"].
Example effect_handler_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)handler_global_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma effect_member f:stack_effect f=true ->List.In f effect_helpers.
Proof.
unfold stack_effect,effect_helpers;repeat rewrite orb_true_iff;intros[[Slot|Pop]|Push];apply in_or_app.
- left;exact(member_name_in _ _ Slot).
- right;apply bool_decide_spec in Pop;subst;now left.
- right;apply bool_decide_spec in Push;subst;right;now left.
Qed.
End Qzedd.

Module Qzede.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz504 Qz502 Qz150 Qz4eb Qz5f Qz2b0 Qz46.
Import Qz51 Qz4f8 Qz4f2 Qz4ed Qzed9 Qzeda Qz4f3 Qz4f1 Qz4f0 Qz4c Qz4d Qz2e4 Qz152.
Import lemmas.
Import Qzedb Qz64 Qzedc Qz2bf Qzdef Qz2f5 Qzedd Qzdff.
Lemma stack_push_placed {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->placed_stack t ev.
Proof.
intros M Fr Ev Live Width Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top).
destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ exact(room_push_placed s t ev base sp cap fp top rv M Fr Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(proj2(grown_push_heap_and_fields s t ev sp cap fp top rv M Fr Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia) Width Run)Top)as(ns & Ptr & Height & Cap & Low' & Span & Lo' & Hi' & Order').
exists ns,(sp+n2w 1)%w,(n2w(increase_capacity cap)),fp,ns.
split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia).
unfold increase_capacity in *;repeat first[assumption|split|lia].
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Live as(base & sp & cap & fp & top & _ & S & C & Size & Limit & _).
destruct(caught_stack_push s t ev sp cap ex M Fr Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
exact(placed_stack_same_data s t ev Eq Live).
Qed.
Lemma stack_pop_placed {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->placed_stack t ev.
Proof.
intros M Fr Ev Live Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top).
assert(Read:eval s(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read s ev 16 sp Ev);[apply(scalar_frame_access s ev 16 M Fr);[lia|reflexivity]|exact S]).
assert(Nonzero:sp<>n2w 0)by(intro E;rewrite E in Read;pose proof(empty_stack_pop_rejects F s (proj1 M) Read)as Bad;rewrite Run in Bad;exact(proj1 Bad)).
assert(Pos:0<w2n sp)by(destruct(N.eq_dec(w2n sp)0);[exfalso;apply Nonzero;rewrite <-(n2w_w2n sp)at 1;now f_equal|lia]).
destruct(stack_pop_frame s t ev sp rv Ev Read Run)as(Gl & Height & Rest).
exists base,(sp-n2w 1)%w,cap,fp,top.
assert(H:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
split;[unfold gas_cell;rewrite Rest;[exact B|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|split;[exact Height|split;[unfold gas_cell;rewrite Rest;[exact C|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|]]].
rewrite Gl,H;repeat first[assumption|split|lia].
- exact(placed_stack_same_data s t ev (pop_exception_memory s t tag ex (proj1 M) Run) Live).
Qed.
End Qzede.

Module Qzedf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzedd Qzedb Qz64.
Example placed_slot_keys:forallb(fun k=>forallb(preserves_key k 5)mark_slot_helpers)(List.map strlit ["scratch_ptr";"frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slot_helper_placed {F}(s t:state 64 F)f args p ls rt ev r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->placed_stack s ev ->
Qz7e.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->placed_stack t ev.
Proof.
intros Name M Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top) Enter Run.
destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *;pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i In;assert(Away:forall j,List.In j mark_safe_slots ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(frame_slots_separate p en ev _ _ _ (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en _ (proj1 M) Safe (p,en)(reached_root _ _) (Qz2b8.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run). }
assert(Keys:forall k,List.In k (List.map strlit ["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(preserves_key_sound k 5 f ((proj1(forallb_forall _ _))Q f (member_name_in _ _ Name)) vs p ls rt L en t r (proj1 M) Run). }
exists base,sp,cap,fp,top;rewrite !Keep by(cbn;auto);rewrite !Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End Qzedf.

Module Qzee0.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Example prelude_active_pointers:keeps_key(strlit "ev")leaves_active child_prelude=true /\keeps_key(strlit "cur_cont")leaves_active child_prelude=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz7e Qz9b0.
Lemma returning_discard_normal {F} fn args p (s t:state 64 F) out vs pc ls sh value u :
evaluate(Seq(Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->
extra.OPT_MMAP (eval s) args=Some vs -> lookup_code(code s)fn vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),u) ->
evaluate(Call(Some(None,None))fn args,s)=(None,set_locals(locals s)u).
Proof.
intros Run A L Body;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (Call _ _ _)) in Run |- *; cbn [evaluate_body] in Run |- *;rewrite A,L in Run |- *.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Body in Run |- *.
destruct(negb _);[discriminate Run|reflexivity].
Qed.
End Qzee0.

Module Qzee1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 Qz2f5 Qz93f Qz1a3 Qz46 Qzdb Qze5 Qz940 Qz941 Qz942.
Open Scope N_scope.
(* stack_keep at the interpreter's own writes. Inside a neutral call every store of the form
   Store(ev+k) value, with k <= 272 and a scalar value, is a geometry site: it writes one word
   inside the current frame, so it misses every stack cell and everything below scratchStart.
   Only the remaining stores stay as obligations. *)
Definition scalar_exp(e:exp 64):bool:=match e with
| panLang.Const _|panLang.Op _ _|panLang.Panop _ _|panLang.Cmp _ _ _|panLang.Shift _ _ _|panLang.Load One _|panLang.Load32 _|panLang.LoadByte _|panLang.BaseAddr|panLang.TopAddr|panLang.BytesInWord=>true
| _=>false end.
Lemma scalar_eval {F}(s:state 64 F) e v:scalar_exp e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn [scalar_exp];intros S E;try discriminate S;cbn [eval] in E.
- injection E as <-;eexists;reflexivity.
- destruct s0;try discriminate S.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval s e)as[[[p]| |]|];try discriminate E.
cbn [ValWord mem_load mem_load_f] in E;destruct(classical_dec _);[|discriminate E].
destruct(memory s p)as[w];injection E as <-;exists w;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_32 _ _ _ _);[|discriminate E];injection E as <-;eexists;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_byte _ _ _ _);[|discriminate E];injection E as <-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(wordLang.word_op _ _);[|discriminate E];
injection E as <-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(pan_op _ _);[|discriminate E];
injection E as <-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;injection E as <-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;
destruct(wordLang.word_sh _ _ _);[|discriminate E];injection E as <-;eexists;reflexivity.
- injection E as <-;eexists;reflexivity.
- injection E as <-;eexists;reflexivity.
- injection E as <-;eexists;reflexivity.
Qed.
Definition ev_offset(e:exp 64):option(word 64):=match e with
| Op asm.Add[Var Global g;panLang.Const k]=>if bool_decide(g=strlit "ev") then Some k else None
| _=>None end.


Lemma ev_offset_eval {F}(s:state 64 F) e k ev dst:ev_offset e=Some k ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s e=Some(ValWord dst) ->dst=(ev+n2w(w2n k))%w.
Proof.
intros O G E;destruct e;try discriminate O;destruct b;try discriminate O.
destruct l as[|e1[|e2[|]]];try discriminate O;destruct e1;try discriminate O;destruct v;try discriminate O;destruct e2;try discriminate O.
cbn [ev_offset] in O;destruct(bool_decide _)eqn:B;[|discriminate O];apply bool_decide_spec in B;subst m;injection O as <-.
rewrite(global_increment_eval s _ _ w G)in E;injection E as <-;rewrite n2w_w2n;reflexivity.
Qed.
(* A geometry site reached with ev placed writes inside the frame. *)


Section Sites.
Context {F:Type}.
(* The neutral-call placement with geometry sites discharged; only other writes remain. *)


(* The same geometry sites miss any address below scratchStart, such as bo+off. *)


End Sites.
End Qzee1.

Module Qzee2.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz19d Qz2b8.
Open Scope N_scope.
(* Locals whose every declaration in the guest (parameter, Dec or DecCall) has shape One. At
   every state of a guest run such a local, when bound, holds a single word: new bindings are
   checked against their declared shape, and Assign, Primitive, ShMemLoad, call returns and
   handlers keep the shape of the existing value (is_valid_value). *)
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Lemma is_one_spec sh:is_one sh=true ->sh=One.
Proof. destruct sh;[reflexivity|discriminate..]. Qed.
Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with
| Dec v sh _ b=>(v,sh)::body_decls b
| DecCall v sh _ _ b=>(v,sh)::body_decls b
| Seq a b|If _ a b=>body_decls a++body_decls b
| While _ b=>body_decls b
| Call(Some(_,Some(_,(_,h))))_ _=>body_decls h
| _=>[] end.
Definition all_decls:list(varname*shape):=
List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Definition bad_names:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(is_one(snd d)))all_decls).
Definition word_name(x:varname):bool:=negb(existsb(fun n=>bool_decide(n=x))bad_names).
Definition decl_ok(v:varname)(sh:shape):bool:=negb(word_name v) || is_one sh.
Fixpoint decls_ok(p:prog 64):bool:=match p with
| Dec v sh _ b=>decl_ok v sh && decls_ok b
| DecCall v sh _ _ b=>decl_ok v sh && decls_ok b
| Seq a b|If _ a b=>decls_ok a && decls_ok b
| While _ b=>decls_ok b
| Call(Some(_,Some(_,(_,h))))_ _=>decls_ok h
| _=>true end.
Definition function_ok(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
decls_ok(fst(snd(snd d))) && forallb(fun ps=>decl_ok(fst ps)(snd ps))(fst(snd d)).
Example guest_functions_ok:forallb function_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decl_ok_one v sh:decl_ok v sh=true ->word_name v=true ->sh=One.
Proof. unfold decl_ok;intros D W;rewrite W in D;cbn in D;exact(is_one_spec _ D). Qed.
Lemma guest_table_in f d:FLOOKUP guest_table f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold guest_table at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma guest_function_ok f d:FLOOKUP guest_table f=Some d ->function_ok(f,d)=true.
Proof.
intros L;pose proof guest_functions_ok as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
(* Map-level invariant. *)
Definition wl_map(m:fmap varname(v 64)):=forall x v,word_name x=true ->FLOOKUP m x=Some v ->shape_of v=One.
Definition word_locals {F}(s:state 64 F):=wl_map(locals s).
Lemma wl_empty:wl_map FEMPTY.
Proof. intros x v _ L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma wl_update m x v:wl_map m ->(word_name x=true ->shape_of v=One) ->wl_map(m |+ (x,v)).
Proof.
intros W S y w N L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as <-;exact(S N)|exact(W y w N L)].
Qed.
Lemma wl_valid m x v w:wl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->wl_map(m |+ (x,v)).
Proof. intros W L S;apply(wl_update m x v W);intros N;rewrite S;exact(W x w N L). Qed.
Lemma wl_restore m x o:wl_map m ->(forall v,o=Some v ->word_name x=true ->shape_of v=One) ->wl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn [res_var].
- exact(wl_update m x v W(O v eq_refl)).
- intros y w N L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w N L)].
Qed.
Lemma valid_local {F}(s:state 64 F) x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w /\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64)) x v:
LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn [MAP ZIP] in I;destruct I as[E|I];[injection E as <- <-;left;cbn in *;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Lemma entry_word_locals {F}(s:state 64 F) f vs b ls rt:code s=guest_table ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->wl_map ls /\decls_ok b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
pose proof(guest_function_ok f _ T)as Ok;unfold function_ok in Ok;cbn [fst snd] in Ok.
apply Bool.andb_true_iff in Ok as(Body & Params);split;[|exact Body].
intros x v N Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(decl_ok_one _ _(Params _ In_)N).
Qed.
Local Opaque evaluate guest_table.
Lemma child_decls_ok {F} p(s:state 64 F) q u:child_run p s q u ->code s=guest_table ->decls_ok p=true ->decls_ok q=true.
Proof.
intros Step C Q;destruct Step;cbn [decls_ok] in Q;repeat match type of Q with(_ && _)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;
try assumption;try(destruct(negb _);assumption);
try match goal with H:entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);exact(proj2(entry_word_locals _ _ vs _ _ _ C L))end.
Qed.
Ltac wl_close W:=first[exact W|exact wl_empty|
(unfold word_locals;cbn [set_ffi set_kvar set_var set_locals locals set_memory set_globals set_global dec_clock set_clock empty_locals];
apply wl_update;[exact W|intros;reflexivity])].
Lemma run_word_locals {F}(x:prog 64*state 64 F):code(snd x)=guest_table ->decls_ok(fst x)=true ->word_locals(snd x) ->
forall r t,evaluate x=(r,t) ->word_locals t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->word_locals u ->forall rr v,evaluate(q,u)=(rr,v) ->word_locals v).
{ intros q u Step Wu;exact(IH(q,u)(child_decreases _ _ _ _ Step)
(path_code _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(child_decls_ok _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact W.
- (* Dec *) cbn [decls_ok] in Q;apply Bool.andb_true_iff in Q as(D & _).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
assert(Wd:word_locals(set_var x val st)).
{ apply(wl_update(locals st)x val W);intros N;rewrite <-S;exact(decl_ok_one _ _ D N). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(wl_restore(locals u)x _ Du);intros w L N;exact(W x w N L).
- (* Assign *) destruct(eval st e)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(wl_valid _ _ _ _ W L Sh).
- (* Primitive *) destruct(OPT_MMAP _ _);[|injection E as <- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(wl_valid _ _ _ _ W L Sh).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- (* Seq *) destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)W _ _ L)as D.
destruct o;[injection E as <- <-;exact D|exact(Desc _ _(seq_right_run _ _ _ _ L)D _ _ E)].
- (* If *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step W _ _ E).
- (* While *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact W].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact wl_empty|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as <- <-;exact W.
- injection E as <- <-;exact W.
- (* Call *) destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact wl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(entry_word_locals st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;first[exact D|exact wl_empty]].
+ destruct(negb _)in E;[injection E as <- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[exact D|exact wl_empty|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & Lw & Sh);exact(wl_valid _ _ _ _ W Lw Sh).
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;exact wl_empty].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact wl_empty].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w & Lw & Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(wl_valid _ _ _ _ W Lw Shw)_ _ E).
- (* DecCall *) cbn [decls_ok] in Q;apply Bool.andb_true_iff in Q as(Dk & _).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact wl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(entry_word_locals st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;first[exact D|exact wl_empty]].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
assert(Wk:word_locals(set_var x val(set_locals(locals st)u))).
{ apply(wl_update(locals st)x val W);intros N;rewrite S;exact(decl_ok_one _ _ Dk N). }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(wl_restore(locals z)x _ Dz);intros w Lw N;exact(W x w N Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- (* ShMemLoad *) destruct vk;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;wl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- injection E as <- <-;exact W.
Qed.
(* Every state reached from a word-local state inside guest code is word-local. *)
Theorem reached_word_locals {F} root(start:state 64 F) p s:code start=guest_table ->decls_ok root=true ->word_locals start ->
reached root start p s ->word_locals s /\decls_ok p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws & Qp);pose proof(path_code _ _ C _ _ Path)as Cs;split;[|exact(child_decls_ok _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn [decls_ok] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(wl_update(locals s)x val Ws);intros N;rewrite <-H0;exact(decl_ok_one _ _ D N).
- exact Ws.
- cbn [decls_ok] in Qp;apply Bool.andb_true_iff in Qp as(Q1 & _);exact(run_word_locals(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs & _ & L & _);exact(proj1(entry_word_locals s _ vs body ls rt Cs L)).
- destruct H as(vs & _ & L & _);exact(proj1(entry_word_locals s _ vs body ls rt Cs L)).
- exact Ws.
- exact(run_word_locals(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w & Lw & Sh);exact(wl_valid _ _ _ _ Ws Lw Sh).
- cbn [decls_ok] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(wl_update(locals s)key val Ws);intros N;rewrite H1;exact(decl_ok_one _ _ D N).
Qed.
(* A word-named local evaluates to a single word. *)
Lemma word_local_eval {F}(s:state 64 F) x v:word_locals s ->word_name x=true ->eval s(Var Local x)=Some v ->exists w,v=Val w.
Proof.
intros W N E;cbn [eval] in E;pose proof(W x v N E)as S.
destruct v as[w| |];[exists w;reflexivity|discriminate S..].
Qed.
End Qzee2.

Module Qzee3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 Qz2f5 Qz93f Qz1a3 Qz46 Qzdb Qze5 Qz940 Qz941 Qz942 Qzee1 Qzee2.
Open Scope N_scope.
Open Scope N_scope.
(* Geometry sites widened to stored values that are word-named locals, which hold single
   words at every reached state (LocalWordShapes). *)
Definition word_value(e:exp 64):bool:=scalar_exp e || match e with Var Local x=>word_name x | _=>false end.


Lemma word_value_length {F}(u:state 64 F) e v:word_locals u ->word_value e=true ->eval u e=Some v ->length(flatten v)=1%nat.
Proof.
intros W Wv E;unfold word_value in Wv;apply Bool.orb_true_iff in Wv as[S|L].
- destruct(scalar_eval u e v S E)as(w & ->);reflexivity.
- destruct e as[| [] x| | | | | | | | | | | | | | ];try discriminate L.
destruct(word_local_eval u x v W L E)as(w & ->);reflexivity.
Qed.


Section Sites.
Context {F:Type}.






End Sites.
End Qzee3.

Module Qzee4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 Qz2f5 Qz93f Qz1a3 Qz46 Qzdb Qze5 Qz940 Qz941 Qz942 Qzee1 Qzee2 Qz943 Qzee3.
Open Scope N_scope.
(* Size-bounded locals. A name whose declared shapes are all struct-free has a bound: the
   largest declared size. By the generic local-shape invariant, the value it holds at any
   reached state flattens to at most that many words. A Store(ev+k) of such a local, with
   k+8*bound <= 280, stays inside the frame. *)
Definition nil_shape(sh:shape):bool:=is_wf_shape([]:list(stcname*struct_info))sh.
Definition nonwf_names:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(nil_shape(snd d)))Qz943.all_decls).
Fixpoint add_bound(x:varname)(n:N)(t:list(varname*N)):list(varname*N):=match t with
| []=>[(x,n)] | (y,m)::r=>if bool_decide(y=x) then (y,N.max m n)::r else (y,m)::add_bound x n r end.
Definition bound_table:list(varname*N):=Eval vm_compute in
List.fold_left(fun t d=>add_bound(fst d)(size_of_shape(snd d))t)Qz943.all_decls [].
Definition name_bound(x:varname):option N:=
if existsb(fun n=>bool_decide(n=x))nonwf_names then None else
match List.find(fun p=>bool_decide(fst p=x))bound_table with Some(_,n)=>Some n | None=>None end.
Definition size_good(x:varname)(sh:shape):bool:=match name_bound x with
| None=>true | Some b=>nil_shape sh && (size_of_shape sh<=?b) end.
Example guest_sizes_good:forallb(function_good size_good)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma LENGTH_length {A}(l:list A):LENGTH l=N.of_nat(length l).
Proof. induction l as[|x l IH];[reflexivity|cbn [LENGTH length];rewrite IH;lia]. Qed.
Lemma bounded_local_length {F}(s:state 64 F) x b v:good_locals size_good s ->name_bound x=Some b ->
eval s(Var Local x)=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn [eval] in E;pose proof(W x v E)as G;unfold size_good in G;rewrite B in G.
apply Bool.andb_true_iff in G as(Wf & Le);apply N.leb_le in Le.
rewrite <-LENGTH_length,(length_flatten_eq_size_of_shape v Wf);exact Le.
Qed.
Definition value_bound(e:exp 64):option N:=if scalar_exp e then Some 1 else
match e with Var Local x=>name_bound x | _=>None end.


Lemma value_bound_length {F}(u:state 64 F) e n v:good_locals size_good u ->value_bound e=Some n ->eval u e=Some v ->
N.of_nat(length(flatten v))<=n.
Proof.
unfold value_bound;intros W B E;destruct(scalar_exp e)eqn:S.
- injection B as <-;destruct(scalar_eval u e v S E)as(w & ->);cbn;lia.
- destruct e as[| [] x| | | | | | | | | | | | | | ];try discriminate B;exact(bounded_local_length u x n v W B E).
Qed.


Section Sites.
Context {F:Type}.


(* Frame placement through a neutral call: every store that is a sized ev site is discharged. *)




End Sites.
End Qzee4.

Module Qzee5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 Qz2f5 Qz93f Qz1a3 Qz46 Qzdb Qze5 Qz940 Qz941 Qz942 Qzee1 Qzee2 Qz943 Qzee3 Qzee4 Qz2b2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* The last ev-relative stores: struct fields of bounded locals (RField i x) and the word
   global evm_empty, whose shape is kept along every reached path. *)
Lemma reached_global_shape {F} root(start:state 64 F) p s n v0:reached root start p s ->FLOOKUP(globals start)n=Some v0 ->
exists v,FLOOKUP(globals s)n=Some v /\shape_of v=shape_of v0.
Proof.
intros Path G;induction Path as[|p s q u Path IH Step];[exists v0;split;[exact G|reflexivity]|].
destruct IH as(v & Gs & Sv);destruct Step;
try solve[exists v;split;[exact Gs|exact Sv]].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H2 Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
Qed.
Lemma nth_flatten_length(vs:list(v 64)) k d:(k<length vs)%nat ->
(length(flatten(nth k vs d))<=length(List.concat(List.map flatten vs)))%nat.
Proof.
revert k;induction vs as[|x vs IH];intros k K;cbn in K;[lia|].
cbn [List.map List.concat];rewrite List.length_app;destruct k as[|k];cbn [nth];[lia|].
specialize(IH k ltac:(lia));lia.
Qed.
Lemma field_local_length {F}(s:state 64 F) x i b v:good_locals size_good s ->name_bound x=Some b ->
eval s(RField i(Var Local x))=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn [eval] in E;destruct(FLOOKUP(locals s)x)as[[w|vs|nm fl]|]eqn:L;try discriminate E.
destruct(i<?LENGTH vs)eqn:I;[|discriminate E];injection E as <-;apply N.ltb_lt in I.
assert(Whole:N.of_nat(length(flatten(RStruct vs)))<=b)by(apply(bounded_local_length s x b _ W B);cbn [eval];exact L).
rewrite LENGTH_length in I;rewrite(EL_nth i vs ltac:(rewrite LENGTH_length;exact I)).
cbn [flatten] in Whole;pose proof(nth_flatten_length vs(N.to_nat i)ARB ltac:(lia))as Le;lia.
Qed.
Definition full_bound(e:exp 64):option N:=match value_bound e with Some n=>Some n | None=>
match e with RField _(Var Local x)=>name_bound x
| Var Global g=>if bool_decide(g=strlit "evm_empty") then Some 1 else None | _=>None end end.
Definition full_site(dst value:exp 64):bool:=match ev_offset dst,full_bound value with
| Some k,Some n=>w2n k+8*n<=?280 | _,_=>false end.
Definition empty_shaped {F}(u:state 64 F):=exists v,FLOOKUP(globals u)(strlit "evm_empty")=Some v /\shape_of v=One.
Lemma full_bound_length {F}(u:state 64 F) e n v:good_locals size_good u ->empty_shaped u ->full_bound e=Some n ->eval u e=Some v ->
N.of_nat(length(flatten v))<=n.
Proof.
unfold full_bound;intros W Em B E;destruct(value_bound e)eqn:Vb.
- injection B as <-;exact(value_bound_length u e _ v W Vb E).
- destruct e as[| [] x| | i e| | | | | | | | | | | | ];try discriminate B.
+ destruct(bool_decide _)eqn:G;[apply bool_decide_spec in G;subst x|discriminate B];injection B as <-.
destruct Em as(w & Gw & Sw);cbn [eval] in E;rewrite Gw in E;injection E as ->.
destruct v as[l| |];try discriminate Sw;cbn;lia.
+ destruct e as[| [] x| | | | | | | | | | | | | | ];try discriminate B;exact(field_local_length u x i n v W B E).
Qed.


Section Sites.
Context {F:Type}.


(* Frame placement through a neutral call with every full ev site discharged. *)




End Sites.
End Qzee5.

Module Qzee6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 Qz2f5 Qz93f Qz1a3 Qz46 Qzdb Qze5 Qz940 Qz941 Qz942 Qzee1 Qzee2 Qz943 Qzee3 Qzee4 Qz2b2 Qzee5 Qz31f.
Open Scope N_scope.
(* The residual store obligation of the joint induction, stated over a whole run from root:
   every reached Store that is not a full ev site, and every StoreByte, misses the stack
   cells of the ev and cur_cont current at that store, whenever those form a frame. It
   mentions only globals and frame geometry, not the memory chain, so it does not presuppose
   the placement being proved. *)
Definition residual_stores {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,stack_cells rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,stack_cells rec ev a ->a<>byte_align dst).
(* A neutral call reached inside such a run keeps the placement. *)


(* The reached lift for a call site reached from root. *)
Lemma call_lift {F} root(start st:state 64 F) p f args pc ls sh:reached root start p st ->calls_here p f args ->
Qz7e.entry_call st f args pc ls sh ->forall q w,reached pc(set_locals ls(dec_clock st))q w ->reached root start q w.
Proof.
intros At Here Entry q w Path.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ At Step)Path).
Qed.
End Qzee6.

Module Qzee7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 Qz2f5 Qz93f Qz1a3 Qz46 Qzdb Qze5 Qz940 Qz941 Qz942 Qzee1 Qzee2 Qz943 Qzee3 Qzee4 Qz2b2 Qzee5 Qz31f Qzee6.
Open Scope N_scope.
(* Frame-neutral program fragments: any guest fragment that keeps ev and cur_cont
   (ClosedGlobalFrame.keeps_key under the neutral allow set) keeps the stack placement through
   its run, given the residual store obligation of the enclosing run. *)
Definition frame_neutral(p:prog 64):bool:=keeps_key(strlit "ev")neutral p && keeps_key(strlit "cur_cont")neutral p.
End Qzee7.

Module Qzee8.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Import Qz2f8.
Local Opaque evaluate guest_table.
(* frame_mem_alloc moves frame_mem_ptr to a value at or below scratch_ptr and leaves every
   other global alone. *)
Theorem frame_alloc_cursor {F}(s t:state 64 F) fp sp val:code s=guest_table ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->
exists q,w2n q<=w2n sp /\globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Sp E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv) in P;rewrite Fp in P;injection P as <-.
apply after_trap_guard in First;[|exact C];destruct First as (Test & Next).
destruct(cmp_lower_false _ _ _ Test) as (avail & n & Diff & Narg & Enough).
destruct(subtract_inputs _ _ _ _ Diff) as (lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim)) in High;rewrite Sp in High;injection High as <-.
cbn [eval set_var set_locals locals] in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n)) in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (qv & v & Calc & Second & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(heap_next fp n)) by(unfold heap_next;rewrite align_bitwise_and;injection Calc as <-;reflexivity).
subst qv;apply after_trap_guard in Second;[|exact C];destruct Second as (Test2 & Done).
destruct(cmp_lower_false _ _ _ Test2) as (z & q & High2 & Qlocal & Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z)) in High2;rewrite Sp in High2;injection High2 as <-.
cbn [eval set_var set_locals locals] in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as <-.
apply(arena_pointer_finish _ _ _ fp (heap_next fp n) _) in Done;
try solve[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as (_ & _ & G);exists(heap_next fp n);split;[exact Cap|].
cbn [globals set_locals];exact G.
Qed.
End Qzee8.

Module Qzee9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz31f Qz19d Qz31a Qz440 Qz43e Qz6d9 Qz4c1 Qz38f Qz2f6 ProtectedGlobal Qz31d Qz4ac Qz1 Qz4a Qz8c Qz2f9 Qz444 Qz447 Qz351 Qz2f4.
Import Qz2b8 Qz1a3 Qz31c Qz6da Qz43b Qz441 Qz942 Qzee8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* The scratch pointer stays at or below a cap (the current continuation record) through any
   fragment whose code makes only lexical scratch releases: every release restores a mark read
   earlier in the same run, while the bound already held. This generalizes the depth-preparation
   argument (DepthWriterOrder/DepthObservedOrder) to any root, with the weaker invariant sp <= cap.
   frame_mem_alloc and frame_mem_release leave scratch_ptr alone. *)
Definition sp_unsafe(p:prog 64):bool:=match p with
|Call _ f args|DecCall _ _ f args _ =>nonlocal_release f args ||bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_release")
|_=>false end.
Example neutral_sp_safe:forallb(excluded_entry sp_unsafe neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition cap_observer(p:prog 64):bool:=match p with
|DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "scratch_mark") |_=>false end.
Example cap_observer_excluded:forallb(excluded_entry cap_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Cap.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=guest_table.
Hypothesis RootExcl:excludes_site sp_unsafe neutral root=true.
Hypothesis RootLive:check_live false root=true.
Hypothesis RootSafe:directly_safe root.
Lemma cap_release_arg(s:state 64 F) p args:reached root en p s ->calls_here p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros At Here;pose proof(excluded_reach sp_unsafe neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn [sp_unsafe] in Good;
apply Bool.orb_false_iff in Good as(G & _);unfold nonlocal_release in G;
rewrite(proj2(bool_decide_spec(strlit "scratch_release"=strlit "scratch_release"))eq_refl)in G;cbn in G;
apply Bool.negb_false_iff in G;
destruct args as[|x [|y tail]];try discriminate G;destruct x;try discriminate G;
match goal with k:varkind|-_=>destruct k end;try discriminate G;
unfold reads_local_mark in G;destruct(bool_decide _)eqn:Eq in G;try discriminate G;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
Lemma cap_no_frame_release(s:state 64 F) p args:reached root en p s ->calls_here p(strlit "frame_mem_release")args ->False.
Proof.
intros At Here;pose proof(excluded_reach sp_unsafe neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn [sp_unsafe] in Good;
apply Bool.orb_false_iff in Good as(_ & G);rewrite(proj2(bool_decide_spec(strlit "frame_mem_release"=strlit "mem_init" \/ strlit "frame_mem_release"=strlit "frame_mem_release"))(or_intror eq_refl))in G;discriminate G.
Qed.
Lemma cap_no_init(s:state 64 F) p args:reached root en p s ->calls_here p(strlit "mem_init")args ->False.
Proof.
intros At Here;pose proof(excluded_reach sp_unsafe neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn [sp_unsafe] in Good;
apply Bool.orb_false_iff in Good as(_ & G);rewrite(proj2(bool_decide_spec(strlit "mem_init"=strlit "mem_init" \/ strlit "mem_init"=strlit "frame_mem_release"))(or_introl eq_refl))in G;discriminate G.
Qed.
Variable cap lower:N.
Definition before_cap_marks:=forall st shape tail,
reached root en(DecCall mark_key shape(strlit "scratch_mark")[] tail)st ->lower<clock st ->scratch_order cap(globals st).
Hypothesis Prior:before_cap_marks.
Lemma cap_writer_order p s q u:reached root en p s ->enters_arena_writer p s q u ->global_post(scratch_order cap)lower q u.
Proof.
intros Site (f & args & ls & sh & In & Here & Enter & ->) r t Run Ok Low Ord.
pose proof(path_code _ _ Code _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold all_writer_exits in Ex;rewrite D in Ex;pose proof(writer_exit_sound _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(scratch_order_agrees cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold exception_fields in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k arena_fields)by(right;exact K).
exact(before_exception_sound 8 k _ (All k A) (set_locals ls(dec_clock s)) t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(cap_no_init s p args Site Here).
- apply(scratch_order_agrees cap(globals s));try exact Ord;
intros k [<-|[<-|[]]];refine (routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look (set_locals ls(dec_clock s)) t _ Cs Run);vm_compute;reflexivity.
- apply(scratch_order_agrees cap(globals s));try exact Ord;
intros k [<-|[<-|[]]];refine (routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look (set_locals ls(dec_clock s)) t _ Cs Run);vm_compute;reflexivity.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look)as(n & _ & N & ->).
destruct(scratch_sized_return n (set_locals ls(dec_clock s)) t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
destruct Ord as(fp & sp & Fg & Sg & O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as <-;rewrite Fg in Fp;injection Fp as <-;specialize(Room(proj1 O)).
exists fp,(scratch_base n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ Qz8c.release_lookup Look)as(w & -> & W & ->).
pose proof(cap_release_arg s p args Site Here)as ->.
destruct(released_checkpoint root en s p _ ls sh w Code RootLive Site Here Enter W)
as(st & shape & tail & Mark & Earlier & Frame & Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp & sp & Fg & Sg & O);rewrite Sg in Saved;injection Saved as <-.
destruct(release_result _ _ _ s t sp v Look Run)as(G & _).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)frame_ptr_key=Some(ValWord fp));rewrite Frame;exact Fg|auto].
- assert(Dl:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dl Look)as(n & _ & Arg & ->).
destruct Ord as(fp & sp & Fg & Sg & O).
destruct(frame_alloc_cursor(set_locals ls(dec_clock s))t fp sp v Cs Fg Sg Run)as(q & Qle & G).
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn;split;[reflexivity|split;[exact Sg|lia]].
- exfalso;exact(cap_no_frame_release s p args Site Here).
Qed.

Lemma cap_post x:reached root en(fst x)(snd x) ->directly_safe(fst x) ->global_post(scratch_order cap)lower(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(global_step_post arena_fields(scratch_order cap) _ lower p s (path_code _ _ Code _ _ Site) Safe _).
- intros g h Eq;apply scratch_order_agrees;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(arena_child_class p s q u Edge (path_code _ _ Code _ _ Site) Safe)as[Child|Writer].
+ exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Child).
+ exact(cap_writer_order _ _ _ _ Site Writer).
Qed.
Lemma cap_child_post p s q u:reached root en p s ->directly_safe p ->child_run p s q u ->global_post(scratch_order cap)lower q u.
Proof.
intros Site Safe Edge;destruct(arena_child_class p s q u Edge(path_code _ _ Code _ _ Site)Safe)as[Child|W].
- exact(cap_post(q,u)(reached_child _ _ _ _ _ _ Site Edge) Child).
- exact(cap_writer_order _ _ _ _ Site W).
Qed.
Lemma cap_child_order p s q u:reached root en p s ->directly_safe p ->
scratch_order cap(globals s) ->child_run p s q u ->lower<=clock u ->scratch_order cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(cap_child_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(cap_child_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as[->| ->];exact I) Low Range).
- exact(cap_child_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(cap_child_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem cap_timed_observer_for (observe:prog 64->bool):
forallb(excluded_entry observe arena_family)(functions guestAst)=true ->scratch_order cap(globals en) ->forall p s,reached root en p s ->
observe p=true ->lower<=clock s ->scratch_order cap(globals s).
Proof.
intros Closed Init p s Path Mark Low.
assert(Track:(directly_safe p /\(lower<=clock s ->scratch_order cap(globals s))) \/excludes_site observe arena_family p=true).
{ clear Mark Low;induction Path.
- left;split;[exact RootSafe|auto].
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Quiet].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|intro L;apply(cap_child_order _ _ _ _ Path Safe (Range ltac:(pose proof(child_clock_bound _ _ _ _ H);lia)) H L)].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body observe arena_family Closed _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step observe arena_family Closed _ _ _ _ C H Quiet). }
destruct Track as[(_ & V)|X];[exact(V Low)|].
pose proof(excluded_reach _ _ Closed p s p s(path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
Theorem cap_timed_observer:scratch_order cap(globals en) ->forall p s,reached root en p s ->
cap_observer p=true ->lower<=clock s ->scratch_order cap(globals s).
Proof. exact(cap_timed_observer_for cap_observer cap_observer_excluded). Qed.
End Cap.
Theorem cap_reached_order {F} root(en s:state 64 F) cap p:code en=guest_table ->
excludes_site sp_unsafe neutral root=true ->check_live false root=true ->directly_safe root ->
scratch_order cap(globals en) ->reached root en p s ->cap_observer p=true ->scratch_order cap(globals s).
Proof.
intros C Ex Lv Sf Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(cap_timed_observer root en C Ex Lv Sf cap(clock s) _ Init p s At Seen (N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st) _ st _ Visit eq_refl eq_refl).
pose proof(path_clock_bound _ _ _ _ Visit);lia.
Qed.
Theorem cap_reached_observer_order {F} root(en s:state 64 F) cap p (observe:prog 64->bool):
forallb(excluded_entry observe arena_family)(functions guestAst)=true ->code en=guest_table ->
excludes_site sp_unsafe neutral root=true ->check_live false root=true ->directly_safe root ->
scratch_order cap(globals en) ->reached root en p s ->observe p=true ->scratch_order cap(globals s).
Proof.
intros Closed C Ex Lv Sf Init Path Mark.
refine(cap_timed_observer_for root en C Ex Lv Sf cap(clock s) _ observe Closed Init p s Path Mark (N.le_refl _)).
intros st sh tail Visit Earlier.
exact(cap_reached_order root en st cap _ C Ex Lv Sf Init Visit eq_refl).
Qed.
(* Run-level form: a run of such a root that resumes keeps fp <= sp <= cap. *)
Theorem cap_run {F} root(en t:state 64 F) cap r:code en=guest_table ->
excludes_site sp_unsafe neutral root=true ->check_live false root=true ->directly_safe root ->
scratch_order cap(globals en) ->evaluate(root,en)=(r,t) ->heap_resumes r ->scratch_order cap(globals t).
Proof.
intros C Ex Lv Sf Init Run Ok.
refine(cap_post root en C Ex Lv cap 0 _(root,en)(reached_root _ _)Sf r t Run Ok(N.le_0_l _)Init).
intros st sh tail Visit _;exact(cap_reached_order root en st cap _ C Ex Lv Sf Init Visit
ltac:(cbn [cap_observer];apply bool_decide_spec;reflexivity)).
Qed.
End Qzee9.

Module Qzeea.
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
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz17 Qz46 Qzdb Qz337 Qze5 Qz150 Qz2b2 Qz940 Qz2b7 Qz941.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* The frame stack with saved arena marks. Besides the links, every nested record keeps at +48
   and +56 the scratch and frame-memory marks taken in the parent before the child was opened:
   m56 <= m48 <= prev (the parent's record) and scratchStart <= m56. finish_child restores
   both pointers to these marks, which re-establishes fp <= sp <= cur_cont for the parent. The
   protected cells grow by [rec+48, rec+64) of every record. *)
Inductive marked_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| marked_base ev:w2n base+104<=w2n ev ->frame_record ev ->gas_cell s base 16=panSem.Word(n2w 0) ->marked_chain s base base ev
| marked_link rec ev parent prev kind m48 m56:w2n rec+104<=w2n ev ->frame_record ev ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->gas_cell s rec 48=panSem.Word m48 ->gas_cell s rec 56=panSem.Word m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n prev ->scratchStart<=w2n m56 ->
w2n ev+280<=w2n prev ->marked_chain s base prev parent ->marked_chain s base rec ev.
Definition marked_placement {F}(s:state 64 F) base oev ocont rec ev:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
marked_chain s base rec ev /\gas_cell s base 0=panSem.Word oev /\gas_cell s base 8=panSem.Word ocont.
Definition marked_cells(rec ev a:word 64):=stack_cells rec ev a \/(w2n rec+48<=w2n a<w2n rec+64).
Lemma marked_framed {F}(s:state 64 F) base rec ev:marked_chain s base rec ev ->framed_chain s base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH].
- exact(framed_base s base ev B R K).
- exact(framed_link s base rec ev parent prev kind B R P V K Nz Gap IH).
Qed.
Lemma marked_stack {F}(s:state 64 F) base oev ocont rec ev:marked_placement s base oev ocont rec ev ->stack_placement s base oev ocont rec ev.
Proof. intros(Ev & Cc & Ch & O0 & O8);exact(conj Ev(conj Cc(conj(marked_framed s base rec ev Ch)(conj O0 O8)))). Qed.
Lemma marked_keep {F}(s t:state 64 F) base rec ev:marked_chain s base rec ev ->
(forall a,marked_cells rec ev a ->memory t a=memory s a) ->marked_chain t base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH];intros Keep.
- apply(marked_base t base ev B R);unfold gas_cell in *;rewrite Keep;[exact K|].
left;left;rewrite(cell_offset base ev 16 R B ltac:(lia));lia.
- assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->gas_cell t rec k=gas_cell s rec k).
{ intros k Kk;unfold gas_cell;apply Keep;unfold marked_cells,stack_cells;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(marked_link t base rec ev parent prev kind m48 m56 B R);try(rewrite Cell by lia;assumption);try assumption.
apply IH;intros a[[In|Far]|In];apply Keep;left;right;destruct(framed_top s base prev parent(marked_framed s base prev parent Tail))as(Bp & _);lia.
Qed.
Lemma marked_placement_keep {F}(s t:state 64 F) base oev ocont rec ev:marked_placement s base oev ocont rec ev ->
(forall a,marked_cells rec ev a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->marked_placement t base oev ocont rec ev.
Proof.
intros(Ev & Cc & Chain & O0 & O8)Keep Et Ct.
pose proof(marked_framed s base rec ev Chain)as Fc.
destruct(framed_top s base rec ev Fc)as(B & R).
assert(Base:forall k,k<=16 ->gas_cell t base k=gas_cell s base k).
{ intros k Kk;unfold gas_cell;apply Keep;left;destruct(framed_base_above s base rec ev Fc)as[<-|Far].
- left;rewrite(cell_offset rec ev k R B ltac:(lia));lia.
- right;rewrite(base_offset s base rec ev k Fc ltac:(lia));lia. }
split;[rewrite Et;exact Ev|split;[rewrite Ct;exact Cc|split;[exact(marked_keep s t base rec ev Chain Keep)|]]].
rewrite !Base by lia;exact(conj O0 O8).
Qed.
Lemma placement_same_marked {F}(s t:state 64 F) base oev ocont rec ev:memory t=memory s ->globals t=globals s ->
marked_placement s base oev ocont rec ev ->marked_placement t base oev ocont rec ev.
Proof.
intros M G P;apply(marked_placement_keep s t base oev ocont rec ev P);[intros a _;rewrite M;reflexivity|rewrite G;reflexivity|rewrite G;reflexivity].
Qed.
(* Marked cells lie outside [rec+24, rec+48) and [rec+64, ev+280): below the frame or above it. *)
Lemma marked_cells_outside(rec ev a:word 64):w2n rec+104<=w2n ev ->marked_cells rec ev a ->w2n a<w2n ev \/w2n ev+280<=w2n a.
Proof. intros B[[In|Far]|In];lia. Qed.
End Qzeea.

Module Qzeeb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 Qz2f5 Qz2f4 Qz93f Qz1a3 Qz46 Qzdb Qze5 Qz940 Qz941 Qz942 Qzee1 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzeea Qz1 Qz337.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Frame-neutral fragments keep the marked placement. The residual obligation now covers the
   marked cells and excludes the two saved-mark stores Store(cur_cont+48|56), which occur only in
   start_child and establish the marks. *)
Definition mark_store(p:prog 64):bool:=match p with
| panLang.Store(Op asm.Add[Var Global c;panLang.Const k])_=>bool_decide(c=strlit "cur_cont") && (bool_decide(k=n2w 48) || bool_decide(k=n2w 56))
| _=>false end.
Example neutral_no_mark_store:forallb(excluded_entry mark_store neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition residual_marked {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,marked_cells rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,marked_cells rec ev a ->a<>byte_align dst).
Lemma marked_full_site_misses {F}(u:state 64 F) dst_e val_e(rec ev dst:word 64) v(a:word 64):
good_locals size_good u ->empty_shaped u ->full_site dst_e val_e=true ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a dst(flatten v).
Proof.
unfold full_site;destruct(ev_offset dst_e)as[k|]eqn:O;[|discriminate];destruct(full_bound val_e)as[n|]eqn:Nb;[|discriminate].
intros W Em G Ev R B D V Where;apply N.leb_le in G.
rewrite(ev_offset_eval u dst_e k ev dst O Ev D).
pose proof(full_bound_length u val_e n v W Em Nb V)as Len.
apply(frame_words_miss ev a(w2n k)_ R);[lia|exact Where].
Qed.
Theorem marked_prog_placement {F} root(start s t:state 64 F) p r base oev ocont rec ev:
code start=guest_table ->checked_writes root=true ->reached root start p s ->
frame_neutral p=true ->decls_good size_good p=true ->excludes_site mark_store neutral p=true ->
good_locals size_good s ->empty_shaped s ->
marked_placement s base oev ocont rec ev ->residual_marked root start ->
evaluate(p,s)=(r,t) ->marked_placement t base oev ocont rec ev /\(forall a,marked_cells rec ev a ->memory t a=memory s a).
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res & Resb)Run.
destruct neutral_frame_globals as(Gev & Gcc);apply Bool.andb_true_iff in Fn as(Kev & Kcc).
pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Placed as(Ev & Cc & Chain & _);destruct(framed_top s base rec ev(marked_framed s base rec ev Chain))as(B & R).
assert(Glob:forall q u,reached p s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec)).
{ intros q u Path;split;[rewrite(proj2(reached_keeps_key(strlit "ev")neutral Gev p s q u Cs Kev Path));exact Ev|
rewrite(proj2(reached_keeps_key(strlit "cur_cont")neutral Gcc p s q u Cs Kcc Path));exact Cc]. }
assert(Keep:forall a,marked_cells rec ev a ->memory t a=memory s a).
{ intros a Cell;refine(clocked_run_cell p s a 0 Cs _(p,s)(reached_root _ _)(reached_checked _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
+ intros e value u dst v Path _ D V;destruct(Glob _ _ Path)as(Eu & Cu).
destruct(full_site e value)eqn:G.
* destruct Em as(w & Gw & Sw).
assert(Es:empty_shaped u).
{ destruct(reached_global_shape p s _ u _ _ Path Gw)as(x & Gx & Sx);exists x;split;[exact Gx|congruence]. }
exact(marked_full_site_misses u e value rec ev dst v a(proj1(reached_good_locals size_good guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(marked_cells_outside rec ev a B Cell)).
* pose proof(excluded_reach mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v rec ev(reached_trans _ _ _ _ _ _ At Path)G NoMark Eu Cu R B D V a Cell).
+ intros e value u dst Path _ D;destruct(Glob _ _ Path)as(Eu & Cu).
exact(Resb e value u dst rec ev(reached_trans _ _ _ _ _ _ At Path)Eu Cu R B D a Cell). }
split;[|exact Keep].
apply(marked_placement_keep s t base oev ocont rec ev Placed Keep).
- exact(run_keeps_key(strlit "ev")neutral Gev(p,s)Cs Kev _ _ Run).
- exact(run_keeps_key(strlit "cur_cont")neutral Gcc(p,s)Cs Kcc _ _ Run).
Qed.
(* finish_child pop on the marked stack: the parent becomes current, and the popped record's
   saved marks are bounded by the parent's record. *)
Theorem marked_finish_pop {F}(u u1 u2:state 64 F) base oev ocont rec ev parent k:
marked_placement u base oev ocont rec ev ->has_word u(strlit "rec")rec ->has_word u(strlit "parent")parent ->
gas_cell u rec 0=panSem.Word parent ->gas_cell u rec 16=panSem.Word k ->k<>n2w 0 ->
evaluate(finish_pop_ev,u)=(None,u1) ->evaluate(finish_pop_cont,u1)=(None,u2) ->
exists prev m48 m56,marked_placement u2 base oev ocont prev parent /\w2n ev+280<=w2n prev /\
gas_cell u rec 48=panSem.Word m48 /\gas_cell u rec 56=panSem.Word m56 /\w2n m56<=w2n m48 /\w2n m48<=w2n prev /\scratchStart<=w2n m56 /\
memory u2=memory u.
Proof.
intros(Ev & Cc & Chain & O0 & O8)R P Saved K Nz E1 E2.
destruct Chain as[ev' B Rd K0|rec0 ev0 parent' prev kind' m48 m56 B Rd P0 V K' Nz' M48 M56 L1 L2 L3 Gap Tail].
{ rewrite K0 in K;injection K as <-;contradiction. }
rewrite Saved in P0;injection P0 as <-.
destruct(global_assign_effect _ _ _ _ E1)as(v1 & V1 & ->);cbn [eval] in V1;unfold has_word in P;rewrite P in V1;injection V1 as <-.
destruct(global_assign_effect _ _ _ _ E2)as(v2 & V2 & ->).
assert(Ru:has_word(set_global(strlit "ev")(ValWord parent)u)(strlit "rec")rec0)by exact R.
destruct(load_scalar_word _ _ _ _ (increment_eval _ _ _ (n2w 8) Ru) V2)as(w & -> & Mw).
change(gas_cell u rec0 8=panSem.Word w)in Mw;rewrite V in Mw;injection Mw as <-.
exists prev,m48,m56;split;[|repeat split;assumption||reflexivity].
refine(conj _(conj _(conj(marked_keep u(set_global(strlit "cur_cont")(ValWord prev)(set_global(strlit "ev")(ValWord parent)u))base prev parent Tail(fun _ _=>eq_refl))(conj O0 O8))));
cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzeeb.

Module Qzeec.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2b4 Qz2a6.

Import Qz2b9 Qz51 Qz2b2 Qz17.
Import Qz7e Qz2ba.
Lemma returning_call_ticks {F} fn args p (s t:state 64 F) out:
evaluate(Seq(panLang.Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->clock s<>0.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body].
destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate].
intros E Z;rewrite Z in E;discriminate E.
Qed.
End Qzeec.

Module Qzeed.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2b4 Qz2a6.

Import Qz2b9 Qz51 Qz2b2.
Import Qz2ba Qz17.
Import Qz7e Qzeec.
Definition resume_record_cells (rec:word 64)(a:word 64):=exists off,off<104 /\a=(rec+n2w off)%w.
(* A reach relation closed under the steps a fragment's proof takes: steps from non-call nodes,
   DecCall continuations, and entries into callees allowed by ok. reached root start is closed
   for any ok; a family-avoiding reach is closed when ok excludes the family. *)
Definition reach_closed {F}(R:prog 64->state 64 F->Prop)(ok:funname->bool):=forall p s q u,R p s ->child_run p s q u ->
(forall k sh f a tl,p=DecCall k sh f a tl ->q=tl \/ok f=true) ->(forall k f a,p=panLang.Call k f a ->ok f=true) ->R q u.
Lemma reached_closed {F} root(start:state 64 F) ok:reach_closed(reached root start)ok.
Proof. intros p s q u R E _ _;exact(reached_child _ _ _ _ _ _ R E). Qed.
Definition fs_ok(f:funname):bool:=bool_decide(f=strlit "frame_start").
Theorem fill_resume_record_frame_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok) fields (s t:state 64 F) rec ret :
R(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In (off,key) fields ->off<104 /\ exists w,has_word s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,
R(function_body guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
stored_fields fields s entry rec /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\ evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof.
revert s;induction fields as [|[off key] rest IH];intros s Path M Rec Keys E;pose proof(proj1 M) as C.
- destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & L & Call & End).
assert(Fn:FLOOKUP guest_table (strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by (vm_compute;reflexivity).
assert(Tick:clock s<>0) by exact(returning_call_ticks _ _ _ _ _ _ E).
pose proof L as Lookup; unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[refine(Cl _ _ _ _(Cl _ _ _ _ Path(seq_left_run _ _ _)ltac:(intros;discriminate)ltac:(intros;discriminate))(called_run _ _ _ _ _ _ One _)ltac:(intros;discriminate)ltac:(intros k f a Eq;injection Eq as _ <- _;apply bool_decide_spec;reflexivity));exists [];auto|];split;[exact M|];split;[reflexivity|split;[intros slot H;reflexivity|split;[intros;reflexivity|auto]]].
- destruct(Keys off key (or_introl eq_refl)) as (Bound & w & W).
destruct(return_after_store _ _ _ _ _ _ E) as (u & Put & Tail).
destruct(stored_word s u _ (Var Local key) _ w (gas_address_eval _ _ _ _ Rec) W Put) as (_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
destruct(IH u (Cl _ _ _ _ Path (seq_right_run _ _ _ _ Put) ltac:(intros;discriminate) ltac:(intros;discriminate)) (mapped_preserved _ _ _ _ Put M) ltac:(rewrite Gu;exact Rec))
as (entry & last & out & At & Code & Cur & Fields & Upper & Start & End).
+ intros i k H;destruct(Keys i k (or_intror H)) as (Rb & x & X);split;[exact Rb|exists x;unfold has_word;rewrite Lu;exact X].
+ exact Tail.
+ exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split].
{intros slot S;specialize(Fields slot S);cbn [saved_key];destruct(saved_key rest slot) as [k|] eqn:Which.
* intros v V;apply Fields;unfold has_word;rewrite Lu;exact V.
* destruct(N.eqb_spec off slot) as [->|Diff].
-- intros v V;rewrite Fields;unfold has_word in V,W;rewrite V in W;injection W as <-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert (D:104<dimword 64) by (vm_compute;reflexivity);apply (proj1(offset_equal rec slot off ltac:(lia) ltac:(lia))) in Eq;congruence. }
split;[|auto].
intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
Qed.
Theorem fill_resume_record_frame {F} root (start:state 64 F) fields (s t:state 64 F) rec ret :
reached root start(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In (off,key) fields ->off<104 /\ exists w,has_word s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,
reached root start(function_body guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
stored_fields fields s entry rec /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\ evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof. exact(fill_resume_record_frame_R(reached root start)(reached_closed root start fs_ok)fields s t rec ret). Qed.
Theorem resume_record_frame {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall off,has_word s(strlit "out_start")off ->gas_cell entry rec 72=panSem.Word off) /\
(forall size,has_word s(strlit "out_size")size ->gas_cell entry rec 80=panSem.Word size) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume resume_fields)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity. }
destruct(fill_resume_record_frame root start resume_fields u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|exact(conj Upper(conj Body End))]];intros x X.
- apply(Fields 72 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- apply(Fields 80 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qzeed.

Module Qzeee.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2b4 Qz2a6.

Import Qz2b9 Qz51 Qz2b2.
Import Qz2ba Qz17.
Import Qz7e Qzeec.
Import Qzeed.
(* resume_record_frame with the saved marks at +48/+56 and the untouched link cells. *)
Theorem resume_record_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok)(s t:state 64 F) rec ret:
R after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,R(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "child_mem_mark")m ->gas_cell entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume resume_fields)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl resume_fields u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|exact(conj Upper(conj Body End))]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 56 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem resume_record_marks {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "child_mem_mark")m ->gas_cell entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof. exact(resume_record_marks_R(reached root start)(reached_closed root start fs_ok)s t rec ret). Qed.
End Qzeee.

Module Qzeef.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4.
Import alignment.
Import Parameters.
(* start_child as a frame-stack transition: from a placed frame (rec0, ev0) with the scratch
   pointer at or below rec0, a returning start_child pushes a new record rec and child frame and
   ends placed at (rec, child) with the scratch pointer at or below rec. The neutral prelude and
   resume code keep the placement under the run's residual store obligation; frame_open is the
   push. The message conditions of frame_open are taken at the open site. *)


Example start_child_fragments:
frame_neutral child_prelude=true /\decls_good size_good child_prelude=true /\excludes_site sp_unsafe neutral child_prelude=true /\
check_live false child_prelude=true /\
frame_neutral after_open=true /\decls_good size_good after_open=true /\excludes_site sp_unsafe neutral after_open=true /\
check_live false after_open=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma prelude_direct:directly_safe child_prelude.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma after_open_direct:directly_safe after_open.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.


Definition empty_allow(f:funname):bool:=neutral f && negb(bool_decide(f=strlit "evm_init")).
Example empty_closed:List.forallb(Qz2f5.entry_ok(strlit "evm_empty")empty_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_empty:keeps_key(strlit "evm_empty")empty_allow child_prelude=true.
Proof. vm_compute;reflexivity. Qed.
End Qzeef.

Module Qzef0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151.
Import Qz7e Qz8c Qz44f Qz352 Qz2f5 Qz324 Qz323 Qz2a5 Qz51 Qz2b9 Qz17.
Definition start_guard_parts:=(match function_body guestFn_start_child with Dec _ _ _ (Seq a(Seq b(Seq c _)))=>(a,b,c)|_=>(panLang.Skip,panLang.Skip,panLang.Skip) end).


Definition start_setup(p:prog 64):=no_body_return p && keeps_key(strlit "ev")leaves_active p &&keeps_key(strlit "cur_cont")leaves_active p &&frame_slot(strlit "cm")p &&frame_slot(strlit "kind")p.
Example start_setup_checked:let '(a,b,c):=start_guard_parts in start_setup a=true /\start_setup c=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition start_bindings {F} (s:state 64 F) parent prev msg kind:=
code s=guest_table /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\has_word s(strlit "cm")msg /\has_word s(strlit "kind")kind.
Lemma advance_start_setup {F} p q (s t:state 64 F) ret parent prev msg kind:start_setup p=true ->
start_bindings s parent prev msg kind ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(p,s)=(None,u) /\start_bindings u parent prev msg kind /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
unfold start_setup;rewrite !andb_true_iff;intros ((((Flow & E) & R) & M) & K) (Cs & Ev & Rec & Msg & Kind) Run.
destruct(seq_return_after p q s t ret (no_body_return_sound _ Flow) Run) as (u & Pre & Body).
exists u;split;[exact Pre|];split;[|exact Body];unfold start_bindings,has_word;rewrite(evaluate_code_invariant _ _ _ _ Pre),
(run_keeps_key _ _ (proj1 active_writer_table)(p,s) Cs E _ _ Pre),(run_keeps_key _ _ (proj2 active_writer_table)(p,s) Cs R _ _ Pre),
(frame_slot_sound _ _ M _ _ _ Pre I),(frame_slot_sound _ _ K _ _ _ Pre I);auto.
Qed.
End Qzef0.

Module Qzef1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz46d Qz2f6.
Import Qz474 Qz473 Qzef0.
Definition quiet_name {F} f:=forall vs p ls rt,lookup_code (a:=64) guest_table f vs=Some(p,(ls,rt)) ->@evm_quiet F p.
Local Opaque guest_table.
Lemma named_quiet_decl {F} allow f d: @quiet_environment F allow ->
FLOOKUP guest_table f=Some(fn_params d,(function_body d,One)) ->check_quiet allow(function_body d)=true ->@quiet_name F f.
Proof.
intros Env D Check vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(check_quiet_sound _ Env _ Check).
Qed.
Local Transparent guest_table.
Definition quiet_names names (f:mlstring):=existsb(fun k=>bool_decide(f=k))names.
Lemma quiet_name_env {F} names:(forall f,List.In f names ->@quiet_name F f) ->@quiet_environment F(quiet_names names).
Proof.
intros H f vs p ls rt Flag L;unfold quiet_names in Flag;apply existsb_exists in Flag as(k & In & Eq);apply bool_decide_spec in Eq;subst;exact(H _ In _ _ _ _ L).
Qed.
Definition basic_names:=map strlit ["state_snapshot";"refill_frame_state_gas";"frame_halt"].
Lemma basic_quiet {F}:@quiet_environment F(quiet_names basic_names).
Proof.
apply quiet_name_env;intros f In;destruct In as[<-|[<-|[<-|[]]]].
- apply(named_quiet_decl (fun _=>false) _ guestFn_state_snapshot);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(named_quiet_decl (fun _=>false) _ guestFn_refill_frame_state_gas);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(named_quiet_decl (fun _=>false) _ guestFn_frame_halt);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
Lemma frame_exception_quiet {F}:@quiet_name F(strlit "frame_exception").
Proof. apply(named_quiet_decl _ _ guestFn_frame_exception basic_quiet);vm_compute;reflexivity. Qed.
Lemma frame_start_quiet {F}:@quiet_name F(strlit "frame_start").
Proof.
apply(named_quiet_decl (quiet_names [strlit "frame_exception"]) _ guestFn_frame_start);[|vm_compute;reflexivity|vm_compute;reflexivity].
apply quiet_name_env;intros f [<-|[]];exact frame_exception_quiet.
Qed.
Lemma after_open_quiet {F}:@evm_quiet F after_open.
Proof.
apply(check_quiet_sound (quiet_names [strlit "frame_start";strlit "state_snapshot"]));[|vm_compute;reflexivity].
apply quiet_name_env;intros f [<-|[<-|[]]];[exact frame_start_quiet|].
intros vs p ls rt L;exact(basic_quiet (strlit "state_snapshot") _ _ _ _ eq_refl L).
Qed.
End Qzef1.

Module LowCells.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 Qz2f5 Qz2f4 Qz93f Qz1a3 Qz46 Qzdb Qze5 Qz940 Qz941 Qz942 Qzee1 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzeea Qzeeb Qz1 Qz337.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Low cells: a set of words below scratchStart (for the receipt record, the protected bo+off
   word) kept through the process run. Frame-geometry stores miss them; every other store
   except the two saved-mark stores must miss them (residual_low, explicit). *)
Section Low.
Variable low:word 64->Prop.
Hypothesis Low:forall a,low a ->w2n a<scratchStart.
Definition residual_low {F} root(start:state 64 F):=
(forall dst_e val_e u dst v,reached root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Definition low_kept {F}(t s:state 64 F):=forall a,low a ->memory t a=memory s a.
Theorem frag_low {F} root(start s t:state 64 F) p r base oev ocont rec ev:
code start=guest_table ->checked_writes root=true ->reached root start p s ->
frame_neutral p=true ->decls_good size_good p=true ->excludes_site mark_store neutral p=true ->
good_locals size_good s ->empty_shaped s ->marked_placement s base oev ocont rec ev ->residual_low root start ->
evaluate(p,s)=(r,t) ->low_kept t s.
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res & Resb)Run a La.
destruct neutral_frame_globals as(Gev & Gcc);apply Bool.andb_true_iff in Fn as(Kev & _).
pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Placed as(Ev & _ & Chain & _);destruct(framed_top s base rec ev(marked_framed s base rec ev Chain))as(B & R).
destruct(frame_record_room ev R)as(_ & Lo).
assert(Below:w2n a<w2n ev)by(pose proof(Low a La)as Hl;unfold scratchStart in *;lia).
refine(clocked_run_cell p s a 0 Cs _(p,s)(reached_root _ _)(reached_checked _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
- intros e value u dst v Path _ D V.
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))
by(rewrite(proj2(reached_keeps_key(strlit "ev")neutral Gev p s _ u Cs Kev Path));exact Ev).
destruct(full_site e value)eqn:G.
+ destruct Em as(w & Gw & Sw).
assert(Es:empty_shaped u).
{ destruct(reached_global_shape p s _ u _ _ Path Gw)as(x & Gx & Sx);exists x;split;[exact Gx|congruence]. }
exact(marked_full_site_misses u e value rec ev dst v a(proj1(reached_good_locals size_good guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(or_introl Below)).
+ pose proof(excluded_reach mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v(reached_trans _ _ _ _ _ _ At Path)G NoMark D V a La).
- intros e value u dst Path _ D;exact(Resb e value u dst(reached_trans _ _ _ _ _ _ At Path)D a La).
Qed.
End Low.
End LowCells.

Module Qzef3.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz2b7 Qz2b8 Qz14f Qz7e Qz431.
Import Qz5e4.
Import Qza7 Qz3e.
Import Qz976 Qz384.
Theorem separate_zero_block {F} d p:zero_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(copy_address_eval s dst x k D X) as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn [zero_lane single_write_safe].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8) in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
injection Read as <-.
split;[intro Eq;apply(f_equal w2n) in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(byte_write_range _ _ _ _ _ _ _ A Inside Put))|exact(proj1(store_keeps_bindings _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.

Lemma separate_zero_loop {F} dst size addr full d p:
zero_block d p ->chunk_checked(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/ w2n dst+size<=w2n addr) ->
@bounded_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t (x & Bound & Cur & D) E.
pose proof(chunk_segment (strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur) as End.
rewrite E in End;exists(chunk_end x size d);split;[apply chunk_end_le,Bound|split;[exact(proj2 End eq_refl)|]].
unfold has_word;rewrite(while_keeps_slot _ _ _ (zero_keeps_slot d p Shape Ordinary) s t None E Logic.I);exact D. }
intros s (x & Bound & Cur & D);remember(size-x) as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(separate_zero_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.

Theorem memzero_separate_range {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/ w2n dst+size<=w2n addr) ->table_writes_separate(function_body guestFn_memzero)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") zero_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(bounded_tail dst size addr).
2:{ apply bounded_tail;[|apply bounded_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(separate_zero_loop dst size addr true 8)|apply(separate_zero_loop dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply bounded_if,bounded_seq.
all:first [apply(separate_zero_loop dst size addr true 32)|apply(separate_zero_loop dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qzef3.

Module Qzef4.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qz944 Qzef1 Qz474 Qz31f.
Import Parameters.
Import alignment.
Import LowCells Qz2b7 Qzef3 Qz5e4 Qz2f4.
Import list.
Import alist.
Open Scope N_scope.
(* Writer families. A run's stores split into those reached without entering a family call,
   and those inside the run of a reached family call. A family summary (all stores of the call
   miss a given address under a region premise at the call site) then discharges the second
   kind, so residual_low and residual_marked reduce to the stores outside family calls plus
   the region premises at the family call sites. *)
Section Family.
Context {F:Type}(W:funname->bool).
(* An entry edge: the target is the callee body, not the caller's continuation or handler (a
   continuation equal to the callee body is treated as not entering). *)
Definition entry_edge(p q:prog 64):Prop:=match p with DecCall _ _ _ _ tl=>q<>tl
|panLang.Call(Some(_,Some(_,(_,h))))_ _=>q<>h |_=>True end.
Definition enters_family(p:prog 64)(s:state 64 F)(q:prog 64)(u:state 64 F):=exists f args ls rt,
W f=true /\calls_here p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s) /\entry_edge p q.
Inductive reached_av(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|av_root:reached_av root start root start
|av_child p s q u:reached_av root start p s ->child_run p s q u ->~enters_family p s q u ->reached_av root start q u.
Definition family_call root(start:state 64 F)(q:prog 64)(e:state 64 F):=exists p s f args ls rt,
reached_av root start p s /\W f=true /\calls_here p f args /\entry_call s f args q ls rt /\e=set_locals ls(dec_clock s).
Lemma av_reached root(start:state 64 F) p s:reached_av root start p s ->reached root start p s.
Proof. induction 1;[apply reached_root|eapply reached_child;eassumption]. Qed.
(* Steps that never enter a family call. *)
Lemma av_step_nc root(start:state 64 F) p s q u:reached_av root start p s ->child_run p s q u ->(forall f a,~calls_here p f a) ->reached_av root start q u.
Proof. intros A E N;apply(av_child _ _ _ _ _ _ A E);intros(f & a & _ & _ & _ & H & _);exact(N f a H). Qed.
Lemma av_step_call root(start:state 64 F) p s q u f a:reached_av root start p s ->child_run p s q u ->calls_here p f a ->W f=false ->reached_av root start q u.
Proof.
intros A E Here Wf;apply(av_child _ _ _ _ _ _ A E);intros(g & b & _ & _ & Wg & H & _).
destruct p;cbn [calls_here] in Here,H;try contradiction;destruct Here as[-> _];destruct H as[<- _];rewrite Wf in Wg;discriminate Wg.
Qed.
Lemma av_step_cont root(start:state 64 F) k sh f a tl s u:reached_av root start(DecCall k sh f a tl)s ->child_run(DecCall k sh f a tl)s tl u ->reached_av root start tl u.
Proof. intros A E;apply(av_child _ _ _ _ _ _ A E);intros(g & b & _ & _ & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Theorem family_split root(start:state 64 F) q u:reached root start q u ->
reached_av root start q u \/exists body e,family_call root start body e /\reached body e q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply av_root.
- destruct IH as[Av|(body & e & Call & In)].
+ destruct(classic(enters_family p s q u))as[(f & args & ls & rt & Wf & Here & Entry & -> & _)|Not].
* right;exists q,(set_locals ls(dec_clock s));split;[exists p,s,f,args,ls,rt;auto 7|apply reached_root].
* left;exact(av_child _ _ _ _ _ _ Av Edge Not).
+ right;exists body,e;split;[exact Call|exact(reached_child _ _ _ _ _ _ In Edge)].
Qed.
(* residual_low from the stores outside family calls and the family summaries *)
Definition residual_low_av(low:word 64->Prop) root(start:state 64 F):=
(forall dst_e val_e u dst v,reached_av root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached_av root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Theorem family_residual_low low root(start:state 64 F):residual_low_av low root start ->
(forall body e,family_call root start body e ->forall a,low a ->table_writes_separate body e a) ->
residual_low low root start.
Proof.
intros(Av & Avb)Sum;split.
- intros dst_e val_e u dst v R Fs Ms D V a La.
destruct(family_split _ _ _ _ R)as[A|(body & e & Call & In)];[exact(Av _ _ _ _ _ A Fs Ms D V a La)|].
exact(proj1(Sum body e Call a La)_ _ _ _ _ In D V).
- intros dst_e val_e u dst R D a La.
destruct(family_split _ _ _ _ R)as[A|(body & e & Call & In)];[exact(Avb _ _ _ _ A D a La)|].
exact(proj2(Sum body e Call a La)_ _ _ _ In D).
Qed.
(* residual_marked likewise; ev and cur_cont at a store inside a family call are those of
   the call site (family functions are neutral). *)
Definition residual_marked_av root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached_av root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,marked_cells rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached_av root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,marked_cells rec ev a ->a<>byte_align dst).
Theorem family_residual_marked root(start:state 64 F):code start=guest_table ->(forall f,W f=true ->neutral f=true) ->
residual_marked_av root start ->
(forall p s f args q ls rt,reached_av root start p s ->W f=true ->calls_here p f args ->entry_call s f args q ls rt ->
forall rec ev a,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->marked_cells rec ev a ->table_writes_separate q(set_locals ls(dec_clock s))a) ->
residual_marked root start.
Proof.
intros C0 Nw(Av & Avb)Sum;split.
- intros dst_e val_e u dst v rec ev R Fs Ms Ev Cc Fr B D V a Ma.
destruct(family_split _ _ _ _ R)as[A|(body & e & (p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->) & In)];
[exact(Av _ _ _ _ _ _ _ A Fs Ms Ev Cc Fr B D V a Ma)|].
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ Ap))as Cs.
destruct(neutral_reached_globals s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge & Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj1(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ _ In D V).
- intros dst_e val_e u dst rec ev R Ev Cc Fr B D a Ma.
destruct(family_split _ _ _ _ R)as[A|(body & e & (p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->) & In)];
[exact(Avb _ _ _ _ _ _ A Ev Cc Fr B D a Ma)|].
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ Ap))as Cs.
destruct(neutral_reached_globals s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge & Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj2(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ In D).
Qed.
End Family.

(* Transfer lemmas. *)
Section Transfer.
Context {F:Type}(W:funname->bool).
Lemma av_trans root(start:state 64 F) p s q u:reached_av W root start p s ->reached_av W p s q u ->reached_av W root start q u.
Proof. intros A B;induction B;[exact A|eapply av_child;eassumption]. Qed.
Definition w_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>W f|_=>false end.


(* A fragment reached outside family calls whose reach never enters a family call inherits the
   full residual obligations from the avoiding ones. *)




Lemma residual_marked_av_at root(start:state 64 F) p s:residual_marked_av W root start ->reached_av W root start p s ->residual_marked_av W p s.
Proof.
intros(Av & Avb)Rp;split.
- intros dst_e val_e u dst v rec ev R;exact(Av _ _ _ _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst rec ev R;exact(Avb _ _ _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
Qed.
Lemma residual_low_av_at low root(start:state 64 F) p s:residual_low_av W low root start ->reached_av W root start p s ->residual_low_av W low p s.
Proof.
intros(Av & Avb)Rp;split.
- intros dst_e val_e u dst v R;exact(Av _ _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst R;exact(Avb _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
Qed.


End Transfer.
End Qzef4.

Module Qzef5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qz51 Qz52 Qz461 Qz460 Qz45f Qz45b Qzdf8 Qzdfe Qz31f Qz2ff Qz19d.
Import Qzed5 Qz1a2 Qz90.
Import Qzed6 Qzdff Qz466 Qz465 Qz6f Qz464 Qzef4.
(* Reached-site form of the checked effect framework: if the root passes the effect check, the
   invariant holds at every node reached from the root without entering a boundary function or an
   arithmetic reader (in particular at every boundary call site), not only at the end of the run. *)
Definition eff_B(boundary:funname->bool)(f:funname):bool:=boundary f||arithmetic_reader 5 f.
Local Opaque arithmetic_reader guest_table guestAst evaluate.
Section effect_sites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis M:mapped start.
Definition Lift(x:state 64 F):=exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u.
Lemma lift_same(x y:state 64 F):memory_globals y=memory_globals x ->Lift x ->Lift y.
Proof. intros E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. Qed.
Lemma lift_get(x:state 64 F):memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x.
Proof. intros D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. Qed.
Lemma lift_start:P start ->Lift start.
Proof. intro Ps;exists start;repeat split;assumption. Qed.
Lemma lift_invocation n site f args:writes_or_reads(effect_function boundary n)f=true ->calls_here site f args ->
preserves_invocation root start Lift site f args.
Proof using Type*.
intros Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
- destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(lift_same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
- assert(Px:P x)by(apply lift_get;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(checked_function_invocation root start P transfer boundary writers M n site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma lift_phrase n p:checked_effects(effect_function boundary n)p=true ->preserves_phrase root start Lift p.
Proof using Type*.
intro Check;refine(invariant_check_sound root start Lift lift_same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(lift_same x t);[exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Pass x t r(path_code _ _(proj1 M)_ _ At)E)|exact L].
- intros site f args Allowed Here;exact(lift_invocation n site f args Allowed Here).
Qed.
Definition RO(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader 5)p.
Definition ck(n:nat)(q:prog 64):=checked_effects(effect_function boundary n)q=true \/RO q=true.
Lemma no_enter_call kind f args(s:state 64 F) body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->
(match kind with Some(_,Some _)=>False |_=>True end) ->enters_family(eff_B boundary)(panLang.Call kind f args)s body(set_locals ls(dec_clock s)).
Proof.
intros Bf En K;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|]]]].
destruct kind as[[d[h|]]|];cbn;[contradiction|exact Logic.I|exact Logic.I].
Qed.
Lemma no_enter_bound key sh f args q(s:state 64 F) body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->body<>q ->
enters_family(eff_B boundary)(DecCall key sh f args q)s body(set_locals ls(dec_clock s)).
Proof. intros Bf En N;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|exact N]]]]. Qed.
Lemma ro_step p(s:state 64 F) q u:RO p=true ->child_run p s q u ->~enters_family(eff_B boundary)p s q u ->code s=guest_table ->
Lift s ->RO q=true /\Lift u.
Proof using Type*.
intros Ro Edge NE C L;unfold RO in *;destruct Edge;cbn[arithmetic_read_only]in Ro;repeat rewrite andb_true_iff in Ro.
- split;[exact Ro|exact(lift_same _ _ eq_refl L)].
- split;[tauto|exact L].
- split;[tauto|].
apply(lift_same s u);[exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p(proj1 Ro)s u None C H)|exact L].
- split;[destruct(negb _);tauto|exact L].
- exfalso;apply NE;destruct kind as[[[[[] k]|][h|]]|];cbn[arithmetic_read_only]in Ro;
(lazymatch type of Ro with false=true=>discriminate Ro |_=>idtac end);
(apply(no_enter_call _ f args s body ls rt);[unfold eff_B;rewrite Ro;apply orb_true_r|exact H|exact Logic.I]).
- destruct(classic(body=q))as[->|N];[split;[tauto|exact(lift_same _ _ eq_refl L)]|].
exfalso;apply NE;apply(no_enter_bound key sh f args q s body ls rt);[unfold eff_B;apply orb_true_iff;right;tauto|exact H|exact N].
- split;[exact Ro|exact(lift_same _ _ eq_refl L)].
- split;[cbn[arithmetic_read_only];exact Ro|].
apply(lift_same s u);[|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Ro(dec_clock s)u r C H2).
- destruct dst as[[[] k]|];cbn[arithmetic_read_only]in Ro;discriminate Ro.
- split;[tauto|].
destruct H as(vs & A & Look & _);rewrite C in Look.
apply(lift_same s _);[|exact L].
exact(arithmetic_reader_sound 5 f(proj1 Ro)vs body ls rt Look(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma ck_step n p(s:state 64 F) q u:checked_effects(effect_function boundary n)p=true ->RO p=false ->child_run p s q u ->
~enters_family(eff_B boundary)p s q u ->reached root start p s ->Lift s ->(exists m,ck m q) /\Lift u.
Proof using Type*.
intros Ck Ro Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold checked_effects in Ck;unfold RO in Ro;destruct Edge;cbn[invariant_check]in Ck;rewrite Ro in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(lift_same _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(lift_phrase n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck |_=>idtac end);apply andb_true_iff in Ck as(_ & Wo).
unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_call(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_call(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(lift_same _ _ eq_refl L)]|].
destruct Ck as(Wo & _);unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_bound key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_bound key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(lift_same _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(byte_flow_sound p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(lift_phrase n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(lift_same _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(lift_same u _ eq_refl(lift_invocation n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem effect_sites q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->Lift x /\exists n,ck n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(lift_start Ps)|exact Ck0].
- destruct IH as(L & n & Ck).
pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+ destruct(ro_step p s q u Ro Edge NE C L)as(Rq & Lu);split;[exact Lu|exists n;right;exact Rq].
+ destruct Ck as[Ck|Ck];[|congruence].
destruct(ck_step n p s q u Ck Ro Edge NE At L)as(Cq & Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites_P q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply lift_get;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(effect_sites q x Ck0 Ps R))].
Qed.
End effect_sites.
End Qzef5.

Module PlacedSites.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Import Qz464 Qzef5 Qzef4.
Local Opaque guest_table guestAst evaluate dispatcher arithmetic_reader.
(* The operand-stack placement at every node reached from a checked root without entering a stack
   effect (stack_push, stack_pop, slot helpers) or an arithmetic reader: in particular at every reached
   stack_push call. Instantiates effect_sites with the placement invariant of placed_opcode_tables. *)
Definition placed_at {F}(ev:word 64)(x:state 64 F):=active_child x ev /\placed_stack x ev.
Section PlacedSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.






End PlacedSites.
End PlacedSites.

Module Qzef7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz504 Qz502 Qz150 Qz4eb Qz5f Qz2b0 Qz46.
Import Qzedb.
Lemma opened_placed_stack {F}(s t:state 64 F)parent kind msg fp0 top0 len ret:
mapped s ->empty_word s ->active_child s parent ->continuation_word s ->has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top0) ->
w2n fp0<=w2n top0 ->(w2n msg+176<=w2n fp0 \/w2n top0<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->guest_arenas t ->
exists child rec,ret=ValWord child /\active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\placed_stack t child /\gas_cell t child 16=panSem.Word(n2w 0).
Proof.
intros M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run (hp & fp & top & (Hp & Fp & Top) & _ & _ & Floor & Order & _).
destruct(frame_open_operand_stack s t parent kind msg fp0 top0 len ret M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run)
as(child & rec & base & -> & Ev & Cur & Arena & Below & Bank & _ & Ptr & Height & Cap).
destruct Arena as(f' & sp' & Fp' & Sp' & Left & Right).
rewrite Fp in Fp';injection Fp' as <-;rewrite Top in Sp';injection Sp' as <-.
exists child,rec;split;[reflexivity|split;[exact Ev|split;[exact Cur|split;[lia|split;[lia|split;[|exact Height]]]]]].
exists base,(n2w 0),(n2w 32),fp,top;split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
change(0<=32 /\0<32<=1024 /\scratchStart<=w2n base /\w2n base+32*32<=w2n child /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp /\w2n fp<=w2n top /\w2n top<=w2n child).
repeat split;try assumption;pose proof(w2n_lt child);lia.
Qed.
End Qzef7.

Module Qzef8.
Import Qz334.
Import Qze77.
Import Qzd6b.
Import Qz9df Qz2a3 Qz5f5.
Import Qze70 Qzced.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze78 Qzd5c Qzd46 Qzce6 Qzce4 Qzcdb.
Import Qz4b9 Qz9e0 Qz9e1 Qzdc9.

Import Qze7d Qzdd4 Qze7a Qzdfe Qzdd5 Qze7f.
Import Qze89.
Import Qz2a3.
Import Qzec7 Qzec9 Qzeca Qzec8 Qz322 Qzd95 Qzaf0 Qzd8e Qzed1 Qz183.
Import Qz2e4 Qz2d9 Qze5 Qzd8c Qz2da Qz4ab Qz2b2 Qz1c1 Qzde9 Qz2f5 Qzd8a.
Import Qzedb Qz64.
Lemma exception_stack_placement {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->placed_stack s ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\empty_word t /\placed_stack t ev.
Proof.
intros M Empty Ev Fr Cur Gap (base & sp & cap & fp & top & B & S & C & Size & Limit & Floor & Fit & Hi & Lo & Low & Ordered & Top) Err Run.
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k (List.map strlit ["scratch_ptr";"frame_mem_ptr";"evm_empty"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i [8;16;232] ->active_cell t ev rec (ev+n2w i)%w (gas_cell s ev i)).
{ intros i In;apply(mapped_handler_cell s t ev rec err rv _ _ M Empty (conj Ev(conj Cur eq_refl)) Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia. }
destruct(Keep 8 (or_introl eq_refl))as(Et & Ct & Bt).
split;[exact Et|split;[exact Ct|split;[destruct Empty as(w & Ew);exists w;rewrite Keys by(right;right;left;reflexivity);exact Ew|]]].
exists base,sp,cap,fp,top;unfold gas_cell;rewrite Bt,(proj2(proj2(Keep 16 ltac:(cbn;auto)))),(proj2(proj2(Keep 232 ltac:(cbn;auto)))),!Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End Qzef8.

Module Qzef9.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qze5 Qz4c.
Local Opaque guestAst guest_table evaluate.
Import Qz94f Qzd8e Qzaf0 ProtectedGlobal Qz2f5 Qzecc Qzecf Qz1 Qz2ff Qz4b Qz162 Qzde8 Qzd6b Qz7f Qz17.
Import Parameters.

Import Qzedb Qzed0 Qzef8 Qzd8a.
Definition startup_stack {F}(s:state 64 F)ev rec:=active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s /\placed_stack s ev.
Lemma startup_stack_data {F}(s t:state 64 F)ev rec:memory_globals t=memory_globals s ->startup_stack s ev rec ->startup_stack t ev rec.
Proof.
intros E(V & C & B & P);pose proof(f_equal snd E:globals t=globals s)as G.
split;[unfold active_child in *;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|exact(placed_stack_same_data s t ev E P)]]].
Qed.
Theorem quiet_start_stack {F}(s t:state 64 F) ev rec ret:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & _).
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:startup_stack before ev rec).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- exact(startup_stack_data s before ev rec (eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body)) Live).
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body)as Same.
destruct(startup_stack_data s st ev rec (eq_trans(f_equal (@memory_globals F) Hst) Same) Live)as(V & R & B & P).
exact(startup_stack_data u before ev rec (f_equal (@memory_globals F) Res) (exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)). }
apply(startup_stack_data last t ev rec End);destruct Pre as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Keep).
assert(W:forall i,i<=232 ->gas_cell last ev i=gas_cell before ev i).
{ intros i Small;unfold gas_cell;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold active_child in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End Qzef9.

Module Qzefa.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzd6c Qzdee Qz9fa Qze04 Qzded Qzd6b Qzc30 Qz161.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qzdeb Qze0f Qz53e.
Import Qz56f Qz570 Qz56b Qz56d Qz17d Qze25 Qz599 Qzda9.
Import Qze0a Qze2b Qze2c Qze26.
Import Qz67b Qze3e Qze40.
Definition read_table_word {F}(s:state 64 F)tab off:word 64:=theWord(gas_cell s tab off).
Definition read_table_instance {F}(s:state 64 F)tab:=Build_table_instance tab(w2n(read_table_word s tab 0))(w2n(read_table_word s tab 8)/8)
(Build_table_arrays(read_table_word s tab 32)(read_table_word s tab 40)(read_table_word s tab 48)(w2n(read_table_word s tab 80)/2)).
Lemma read_reusable_instance {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->read_table_instance s(table_address r)=r.
Proof.
destruct r as[tab size lanes [ks ns ord half]];intros(_ & _ & _ & Min & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
change(insertion_table_layout s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
destruct Lay as((HR & NR & OR) & KL & KN & P & W & (_ & Len) & (_ & Str) & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
change(node_header s tab(pool_head slots)next(2*half)(8*lanes))in Head.
pose proof(proj2(Head 80 (n2w(2*half))ltac:(auto)))as Cap.
unfold read_table_instance,read_table_word;cbn[table_address];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n heap_limit)with 2952790016 in OR.
assert(Bounds:size<dimword 64 /\8*lanes<dimword 64 /\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma reusable_address_unique {F}(s:state 64 F)hp stop a b:
reusable_instance_ready s hp a ->reusable_instance_ready s stop b ->table_address a=table_address b ->a=b.
Proof. intros A B Same;rewrite <-(read_reusable_instance s hp a A),<-(read_reusable_instance s stop b B);now rewrite Same. Qed.
End Qzefa.

Module Qzefb.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Definition linked_access_group {F}(s:state 64 F) hp msg (other:list table_instance):=
exists account storage, List.Forall2(represents_block_row s msg)message_access_rows [account;storage] /\
linked_or_empty s account /\linked_or_empty s storage /\
exists owns,reusable_instance_group s hp owns(other++[account;storage]) /\
List.NoDup(map table_address(other++[account;storage])).
Lemma linked_access_snapshot {F}(s:state 64 F) hp msg child other:
linked_access_group s hp msg other ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->
load_table(memory s)child 176=load_table(memory s)msg 160 ->
exists account storage,table_address account=load_table(memory s)child 168 /\table_address storage=load_table(memory s)child 176 /\
table_bytes account=20 /\table_bytes storage=52 /\truncate_row s hp account /\truncate_row s hp storage /\
apart_from(instance_segments storage)account.
Proof.
intros(a & b & Rows & A & B & owns & (Items & Apart) & Unique) Ca Cb.
inversion Rows as[|? ? ? ? RA Rest];subst;inversion Rest as[|? ? ? ? RB End];subst.
destruct RA as((Da & Sa) & Wa & _),RB as((Db & Sb) & Wb & _).
change(gas_cell s msg 152=Word(table_address a))in Sa.
change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a (other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ib:List.In b (other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ne:table_address a<>table_address b).
{ rewrite map_app in Unique;change(List.NoDup(map table_address other++[table_address a;table_address b]))in Unique.
apply(List.NoDup_remove_2 (map table_address other)[table_address b](table_address a))in Unique.
intro E;apply Unique;apply in_or_app;right;cbn;auto. }
exists a,b;rewrite Ca,Cb;unfold load_table,gas_cell in *;rewrite Sa,Sb.
repeat first[reflexivity|exact Wa|exact Wb|exact A|exact B|apply(proj1(Items a Ia))|apply(proj1(Items b Ib))|exact(Apart a b Ia Ib Ne)|split].
Qed.
End Qzefb.

Module Qzefc.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Definition child_table_region(child:word 64)(b:word 64)(n:N):=b=child /\n=280.
Definition child_access_rows {F}(s:state 64 F)hp child account storage:=
table_address account=load_table(memory s)child 168 /\table_address storage=load_table(memory s)child 176 /\
table_bytes account=20 /\table_bytes storage=52 /\truncate_row s hp account /\truncate_row s hp storage /\
apart_from(instance_segments storage)account /\apart_from(child_table_region child)account /\apart_from(child_table_region child)storage.
Lemma older_instance_apart_child {F}(s:state 64 F)floor r child:
reusable_instance_ready s floor r ->w2n floor<=w2n child ->apart_from(child_table_region child)r.
Proof.
intros(Base & Width & Wide & Contents) Low b len c n [-> ->] Seg;right.
destruct(reusable_table_contents_segments s floor _ _ _ _ Contents Base Wide c n Seg)as(_ & _ & End);lia.
Qed.


Lemma reached_child_rows_supply_entries {F}(start:state 64 F):
(forall s child,reached Qz1d.entry_call start(function_body guestFn_rollback_child_access)s ->
has_word s(strlit "child")child ->exists hp a b,w2n child+280<=dimword 64 /\child_access_rows s hp child a b) ->
separated_rollback_entry_rows start.
Proof.
intros All s child At C;destruct(All s child At C)as(hp & a & b & Room & Pa & Pb & Wa & Wb & Ra & Rb & Sep & ChildA & ChildB).
exists hp,a,b;exact(conj(proj1(child_rollback_cells_apart a child Room ChildA))(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Sep))))))).
Qed.
End Qzefc.

Module Qzefd.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzd6c Qzdee Qz9fa Qz599 Qze04 Qzded Qzd6b Qzc30.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qzdeb Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz161 Qz52c.
Import Qze19 Qze1a Qze1d Qze15.
Import Qze1e Qz562.
Import Qze20 Qze3d Qze39 Qze3c Qz66e Qz66d Qz679.
Import Qze44 Qze48 Qz67b Qz5c5 Qze1f.
Import Qz98d Qzdea Qze49.
Import Qze4c.
Import Qze50 Qze4d.
Theorem reusable_set_segment {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->table_outside_segment base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qz9fd.table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,array_capacity;lia).
assert(Rdy:ready_routed_table s tab(array_keys a)(array_nodes a)(array_order a)size(Qz9fd.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier /\w2n frontier<=cap+1 /\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(setter_segment_frame s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qz9fd.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V (or_intror(conj Width(conj Rdy Bounds))) LowBase Len Top Apart Run cell Own).
+ refine(public_routed_pool_frame s t r pos frontier live tag i rest root (Word value) key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End Qzefd.

Module Qzefe.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzd6c Qzdee Qz9fa Qz599 Qze04 Qzded Qzd6b Qzc30.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qzdeb Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz161 Qz52c.
Import Qze19 Qze1a Qze1d Qze15.
Import Qze1e Qz562.
Import Qze3d Qze39 Qze3c Qz66e Qz66d Qz679.
Import Qze44 Qze48 Qz67b Qz5c5 Qze1f.
Import Qze52 Qze53 Qze20 Qzdea Qze49.
Import Qzdec.
Import Qze56 Qze57 Qz843.

Import Qzefd Qze51 Qzefc Qze55 Qze58.
Theorem nonwarm_set_child_rows {F}(s t:state 64 F)hp child account storage target key value ret:
child_access_rows s hp child account storage ->frame_record child ->
reusable_instance_ready s hp target ->apart_from(instance_segments account)target ->apart_from(instance_segments storage)target ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->has_word s(strlit "t")(table_address target) ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
child_access_rows t hp child account storage.
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Fr Ready Aa Ab Ptr Limit M T K V Run.
pose proof(reusable_set_segment s t hp target key value ret Ready Ptr Limit M T K V Run)as W.
pose proof(reusable_set_high s t hp target key value ret Ready Ptr Limit M T K V Run)as High.
assert(P:forall r,truncate_row s hp r ->apart_from(instance_segments r)target ->truncate_row t hp r).
{ intros r R Sep;apply(truncate_row_segments s t hp r R (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base & Width & Wide & Contents) & _).
intros b n x Seg Own;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b n Seg)as(Low & Len & Top).
exact(W b n x Low Len Top(proj1(apart_as_segments _ _)Sep b n Seg)Own). }
assert(Keep:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply High;destruct Fr as(Low & End & _);change(w2n heap_limit<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_access_rows;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qzefe.

Module Qzeff.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qzd6b Qzd68.
Import Qzd77.
Import Qz154 Qzd78 Qzdec Qzdeb Qzd6c Qzdea Qz9fa Qz2bf Qzded Qz5d3 ProtectedGlobal Qz2f5.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz2f5.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import Qze49 Qze1e Qze48 Qz161 Qze15 Qze1d.
Import Qze5 Qzefa Qzefc Qzefe Qz843.
Lemma rebase_child_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\child_access_rows s hp child a b.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(reusable_address_unique s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor hp b storage(proj1 Rb)Bready Pb)).
exists hp;split;[exact H|split;[exact Al|split;[exact Limit|]]].
unfold child_access_rows;rewrite Ac,St;unfold load_table;rewrite Sa,Sb;split;[exact Pa|split;[exact Pb|]].
rewrite <-Aeq in Aready;rewrite <-Beq in Bready;exact(conj Wa(conj Wb(conj(conj Aready(proj2 Ra))(conj(conj Bready(proj2 Rb))(conj Apart(conj Ca Cb)))))).
Qed.
End Qzeff.
