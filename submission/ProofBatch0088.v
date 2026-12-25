From Candidate Require Import ProofBatch0067 ProofBatch0040 ProofBatch0051 ProofBatch0056 ProofBatch0039 ProofBatch0012 ProofBatch0002 ProofBatch0000 ProofBatch0024 ProofBatch0044 ProofBatch0004 ProofBatch0010 ProofBatch0007 ProofBatch0059 ProofBatch0037 ProofBatch0054 ProofBatch0053 ProofBatch0006 ProofBatch0027 ProofBatch0062 ProofBatch0057 ProofBatch0029 ProofBatch0021 ProofBatch0060 ProofBatch0003 ProofBatch0014 ProofBatch0066 ProofBatch0022 ProofBatch0023 ProofBatch0042 ProofBatch0069 ProofBatch0011 ProofBatch0055 ProofBatch0072 ProofBatch0025 ProofBatch0013 ProofBatch0087 ProofBatch0084 ProofBatch0083 ProofBatch0036 ProofBatch0070 ProofBatch0064 ProofBatch0035 ProofBatch0001 ProofBatch0031 ProofBatch0030 ProofBatch0034 ProofBatch0041 ProofBatch0076 ProofBatch0032 ProofBatch0078 ProofBatch0085 ProofBatch0058 ProofBatch0063 ProofBatch0074 ProofBatch0082 ProofBatch0071 ProofBatch0038 ProofBatch0068 ProofBatch0043 ProofBatch0075 ProofBatch0048 ProofBatch0073 ProofBatch0052 ProofBatch0086 ProofBatch0050 ProofBatch0065 ProofBatch0081 ProofBatch0045 ProofBatch0009 ProofBatch0077 ProofBatch0080 ProofBatch0049 ProofBatch0028 ProofBatch0061 ProofBatch0005 ProofBatch0008 ProofBatch0016 ProofBatch0026.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.

Module Qz1e80.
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
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c Qz6ad.
Import Qz1532 Qz1190 Qzdd7 Qz8f.
Import Qzf0d Qz151f Qzd64 Qzd60 Qz6aa.

Import Qz1540 Qz6a5 Qze40 Qzd65 Qzd52 Qz184 Qz8c5.

Import Qz1541 Qz1542 Qz31e.

Import Qz1556 Qz1543 Qz105f Qz16e2 Qz32a Qzef.
Import Qz1555 Qz1551 Qz154e Qzdcd Qz1ba Qzdcb.
Lemma journal_set_table_argument {F}(s:state 64 F)f x xs ls rt:
code s=guest_table ->journal_name f=true ->Qz81.entry_call s f(x::xs)(function_body guestFn_jset)ls rt ->
f=strlit "jset" /\exists tab,has_word(set_locals ls(dec_clock s))(strlit "t")tab /\eval s x=Some(ValWord tab).
Proof.
intros C Name(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval s)(x::xs)=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:E in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)xs)as[tail|]in Args;[|discriminate Args];injection Args as <-.
unfold journal_name in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite C in Lookup.
- assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool eqn:G in Lookup;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in G as(_ & Types);apply bool_decide_spec in Types;inversion Types as[|a b aa bb Sh Rest];subst.
destruct(shaped_one v(eq_sym Sh))as(tab & ->);split;[reflexivity|exists tab;destruct tail as[|a [|b rest]];split;congruence || reflexivity].
- assert(D:FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;discriminate Lookup.
Qed.
End Qz1e80.

Module Qz1e81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import Qz5 Qz3 Qz1 Qz159 Qz4f Qz6f5 Qzde Qz4a Qzef6 Qz16a Qz9d Qzc08 Qz670 Qzebc Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze99 Qzf0d Qz1e77 Qz1cfb Qzdcd Qzd52 Qzc06 Qzf51.
Import Qz1e78 Qz18 Qz81 Qze1 Qz2ac Qz54 Qzf4e Qzdd3 Qz1c36 Qz1e79 Qz1e7b Qz1556 Qz1524.
Import Qze97 Qz16ee Qze96.
Import Qz1e7c Qz1c3a Qz1540 Qz1466 Qzed2 Qz1522.
Import Qz1e7d Qz1e Qz1c3b.
Import Qz1541 Qz679 Qze3 Qz1543 Qz1e80 Qz16da Qz1557.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[journal_table_field off;key;value]).
End Qz1e81.

Module Qz1e82.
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
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54.
Import Qz1532 Qz16a Qz1530.
Import Qz16e6 Qz16e3 Qz16e8 Qz1557 Qz4f5 Qz64f Qz55 Qzf0d Qz6ad Qz6ac Qz17c.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Import Qz154e Qz1560 Qz16ea Qz16e5 Qz16e2 Qz1555 Qz16e4 Qz1551 Qz1562 Qz1535 Qz154a Qz1556 Qz1566.
Import Qz1e75 Qz1e7d Qz1e7e Qz1e77 Qzf51 Qzef6 Qz6f5 Qzde.
Import Qz1e7f Qze3 Qz1e.
Import alignment.
Import Qz15b0 Qz11ab Qz1532 Qz1285 Qz1cfb.
Import Qz1c Qz1c7 Qze50 Qz1e81 Qz1541 Qz16d Qz40 Qz2d2 Qz101f Qz67.
Import lemmas.
Definition code_slice_set:prog 64:=panLang.Call(Some(None,None))(strlit "jset")[journal_table_field 48;Var Local(strlit "h");Var Local(strlit "sl")].
Definition code_slice_stores:prog 64:=Seq(Store(Var Local(strlit "sl"))(Var Local(strlit "code")))
(Seq(Store(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")))code_slice_set).
Definition code_slice_install:prog 64:=DecCall(strlit "sl")One(strlit "alloc")[Const(n2w 16)]code_slice_stores.
Local Lemma scalar_descriptor_store {F}(s t:state 64 F) de ve addr word:
eval s de=Some(ValWord addr) ->eval s ve=Some(ValWord word) ->evaluate(Store de ve,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall p,p<>addr ->memory t p=memory s p.
Proof.
intros D V E;pose proof(store_scalar_other s t de ve addr (panSem.Word word) D V E)as W.
destruct(store_step de ve s t None E)as[(X & _)|(_ & d & v & m & _ & _ & _ & ->)];[discriminate X|exact(conj eq_refl(conj eq_refl W))].
Qed.
End Qz1e82.

Module Qz1e83.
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
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e.
Import Qz48f Qz491 Qz467 Qz499.
Lemma catches_evm_error {F} f args key h:
@avoids_evm_error F h ->@avoids_evm_error F (panLang.Call(Some(None,Some(strlit "EvmErr",(key,h)))) f args).
Proof.
intros Safe s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;discriminate E.
- destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in E.
+ destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exact(Safe (set_var key exn (set_locals(locals s)z)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E).
+ injection E as Z _ _;subst tag;discriminate Tag.
Qed.
Definition create_exception_handler:=match creation_deposit_handler with
|Dec _ _ _ (panLang.Call (Some(_,Some(_,(_,h)))) _ _)=>h|_=>panLang.Skip end.
Example create_handler_shape:creation_deposit_handler=Dec(strlit "err")One(Const(n2w 0))
(panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",create_exception_handler))))(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]).
Proof. reflexivity. Qed.
Example create_handler_safe:evm_error_free(evm_safe_callee 16)create_exception_handler=true /\
evm_error_free(evm_safe_callee 16)failed_create_restore=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem creation_prefix_avoids_evm {F}:@avoids_evm_error F creation_finish_prefix.
Proof.
destruct failed_prefix_shape as(Outer & Snap & Cond);rewrite Outer;apply avoids_branch.
- rewrite Snap;apply avoids_dec;rewrite Cond;apply avoids_branch.
+ rewrite create_handler_shape;apply avoids_dec,catches_evm_error.
exact(evm_error_free_sound _ (@evm_safe_callee_sound F 16) _ (proj1 create_handler_safe)).
+ exact(evm_error_free_sound _ (@evm_safe_callee_sound F 16) _ (proj2 create_handler_safe)).
- exact(evm_error_free_sound _ (@evm_safe_callee_sound F 16) panLang.Skip eq_refl).
Qed.
End Qz1e83.

Module Qz1e84.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 ProtectedGlobal Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.
Import Qz498 Qz47a Qz49a Qz48b Qz47b.
Import Qz6e3 Qz88c Qz49b Qz4b0 Qzd0 Qz67 Qz4d Qz8f Qz2dd.
Definition creation_install_tail:=match create_deposit_tail with DecCall _ _ _ _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
End Qz1e84.

Module Qz1e85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz1e83 Qz499 Qz467 Qz1884 Qze50 Qz1c7.
Import Qz2c8 Qz496 Qz17b ProtectedGlobal Qz2b5 Qz8c.
Import Qz159 Qz1e84 Qz6e3 Qz679 Qz8f Qz4a Qz4f Qzef6 Qz1285 Qzfd Qz9d Qzf4e Qz184 Qz81 Qz51.
Import lemmas.
Import extra.
Import Qz7 Qz416 Qz414 Qz698 Qz41a Qz697 Qz418 Qz378 Qz16e6 Qzc08 Qzc06 Qze99 Qzebc Qzeed Qz6f5.
Import Qz89.
Definition set_code_updates:=match function_body guestFn_set_code with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ updates))=>updates|_=>panLang.Skip end.
End Qz1e85.

Module Qz1e86.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzde Qz4a Qz1cfb Qze99 Qz15b0 Qzf0d Qzef6 Qzf51 Qz6f5 Qz159 Qz4f.
Open Scope N_scope.
Definition live_child_table_layout {F}(s:state 64 F) child:Prop:=exists bs tx msg fence first owns,
runtime_tables_owning s bs tx msg fence first owns /\load_table(memory s)child 168=load_table(memory s)msg 152 /\load_table(memory s)child 176=load_table(memory s)msg 160.
End Qz1e86.

Module Qz1e87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qze3 Qz18 Qz4a Qzde Qzf51 Qz1e82 Qz1e85 Qzc14 Qz2dd Qz64 Qz1 Qz8f Qz6e3 Qz64f.
Import asm.
Import Qz1e86.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition code_cache_guard:exp 64:=Cmp Equal (Var Local(strlit "eq")) (panLang.Const(n2w 0)).
Definition code_account_updates:=match set_code_updates with Seq _ (DecCall _ _ _ _ body)=>body|_=>panLang.Skip end.
End Qz1e87.

Module Qz1e88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz1e83 Qz499 Qz467 Qz1884 Qze50 Qz1c7.
Import Qz2c8 Qz496 Qz17b ProtectedGlobal Qz2b5 Qz8c.
Import Qz159 Qz1e84 Qz6e3 Qz679 Qz8f Qz4a Qz4f Qzef6 Qz1285 Qzfd Qz9d Qzf4e Qz184 Qz81 Qz51.
Import lemmas.
Import extra.
Import Qz109d Qz16d.

Definition set_code_account_tail:prog 64:=Seq
(Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")])
(Seq(Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h")))
(Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0))))).
End Qz1e88.

Module Qz1e89.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz1e83 Qz499 Qz467 Qz1884 Qze50 Qz1c7.
Import Qz2c8 Qz496 Qz17b ProtectedGlobal Qz2b5 Qz8c.
Import Qz159 Qz1e84 Qz6e3 Qz679 Qz8f Qz4a Qz4f Qzef6 Qz1285 Qzfd Qz9d Qzf4e Qz184 Qz81 Qz51.
Import lemmas.
Import extra.
Import Qz109d Qz16d.

Import Qz1e88 Qz12a8 Qzddd Qz1e82 Qz54 Qz2dd.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem placed_code_account_high {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(Qz1e82.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(full_globals_sound key _ (preserves_key_sound key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem placed_code_account {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin.
Proof.
intros M HP Al Fit Hash Run;destruct(placed_code_account_high s t hp hash ret M HP Al Fit Hash Run)
as(en & fin & v & At & Key & A & Heap & Names & E & Last & _).
exists en,fin,v;auto 12.
Qed.

Import Qz609 Qz332 Qz318 Qz454.
End Qz1e89.

Module Qz1e8a.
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
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54.
Import Qz1532 Qz16a Qz1530.
Import Qz16e6 Qz16e3 Qz16e8 Qz1557 Qz4f5 Qz64f Qz55 Qzf0d Qz6ad Qz6ac Qz17c.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Import Qz154e Qz1560 Qz16ea Qz16e5 Qz16e2 Qz1555 Qz16e4 Qz1551 Qz1562 Qz1535 Qz154a Qz1556 Qz1566.
Import Qz1e75 Qz1e7d Qz1e7e Qz1e77 Qzf51 Qzef6 Qz6f5 Qzde.
Import Qz1e7f Qze3 Qz1e.
Import alignment.
Import Qz15b0 Qz11ab Qz1532 Qz1285 Qz1cfb.
Import Qz1c Qz1c7 Qze50 Qz1e81 Qz1541 Qz16d Qz40 Qz2d2 Qz101f Qz67.
Import lemmas.
Import Qz1e82 Qz173 Qz1e80 Qz1543 Qz679 Qzddd Qz19d2 Qz54.
Theorem placed_code_slice_high {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")codeptr ->has_word s(strlit "code_len")n ->
evaluate(code_slice_install,s)=(None,t) ->
exists en fin val tab,reached code_slice_install s(function_body guestFn_jset)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")hash /\has_word en(strlit "value")hp /\
gas_cell en tx 48=Word tab /\table_heap_frame s en hp (heap_next hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return val),fin) /\state_frame t=state_frame fin /\forall a,w2n heap_limit<=w2n a ->memory en a=memory s a.
Proof.
intros Ms H Fit Ts Hs Code Len Run;pose proof(reached_root code_slice_install s)as At.
destruct(normal_bind _ _ _ _ _ s t Run)as(args & p & ls & sh & val & z & last & Args & Look & Al & Stores & ->).
change(Some[ValWord(n2w 16)]=Some args)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by(exact(normal_bind_clock _ _ _ _ _ s _ Run)).
assert(Ent:Qz81.entry_call s(strlit "alloc")[Const(n2w 16)]p ls sh)by(exists[ValWord(n2w 16)];auto).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 16) val (proj1 Ms) eq_refl Al)as(base & P & Size & Hi & -> & Mem & G)end.
change(heap_ptr_at s base)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;specialize(Size Fit);change(w2n hp+16<=w2n(heap_next hp(n2w 16)))in Size.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Al eq_refl eq_refl))as Start.
lazymatch type of Stores with evaluate(_,?entry)=_=>set(b:=entry)in * end.
assert(Sl:has_word b(strlit "sl")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:has_word b(strlit "code")codeptr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Code).
assert(Nb:has_word b(strlit "code_len")n)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(seq_done _ _ _ _ Stores)as(u & S0 & Tail);destruct(seq_done _ _ _ _ Tail)as(v & S8 & Put).
destruct(Qz1e82.scalar_descriptor_store b u (Var Local(strlit "sl"))(Var Local(strlit "code")) hp codeptr Sl Cb S0)as(Lu & Gu & W0).
assert(Su:has_word u(strlit "sl")hp)by(unfold has_word;rewrite Lu;exact Sl).
assert(Nu:has_word u(strlit "code_len")n)by(unfold has_word;rewrite Lu;exact Nb).
destruct(Qz1e82.scalar_descriptor_store u v (increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")) (hp+n2w 8)%w n(increment_eval _ _ _ _ Su) Nu S8)as(Lv & Gv & W8).
pose proof(reached_child _ _ _ _ _ _ Start(seq_right_run _ _ _ _ S0))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ S8))as Visit.
assert(Global:globals v=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 16))))by(rewrite Gv,Gu;exact G).
assert(Ptr:heap_ptr_at v(heap_next hp(n2w 16)))by(unfold heap_ptr_at;rewrite Global,FLOOKUP_UPDATE;reflexivity).
pose proof(Qz1c7.reached_domain _ _ _ _ Visit)as D.
pose proof(Qze50.reached_byte_order _ _ _ _ Visit)as B.
assert(Keep:forall addr,w2n addr+8<=w2n hp \/scratchStart<=w2n addr ->memory v addr=memory s addr).
{ intros addr Bound;rewrite W8,W0;[exact(f_equal(fun m=>m addr)Mem)|intro Eq;subst addr;change(w2n heap_limit)with scratchStart in Hi;lia|intro Eq;subst addr;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Hi;lia);change(w2n heap_limit)with scratchStart in Hi;lia]. }
destruct(returning_local_call v last None _ _ Put)as(pc & env & rt & value & fin & EntJ & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ Visit(called_run _ _ _ _ _ _ _ EntJ))as Enter.
pose proof(path_code _ _ (proj1 Ms)_ _ Visit)as Cv.
assert(Fs:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
pose proof EntJ as(vs & Av & Lk & _);pose proof(mapped_body v _ _ _ _ _ _ _ _ Cv Fs Lk)as ->.
destruct(journal_set_table_argument v (strlit "jset")(journal_table_field 48)[Var Local(strlit "h");Var Local(strlit "sl")]env rt Cv eq_refl EntJ)as(_ & tab & Tab & Tv).
assert(Hv:has_word v(strlit "h")hash).
{ unfold has_word;rewrite Lv,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hs. }
assert(Sv:has_word v(strlit "sl")hp)by(unfold has_word;rewrite Lv;exact Su).
change(extra.OPT_MMAP(eval v)[journal_table_field 48;Var Local(strlit "h");Var Local(strlit "sl")]=Some vs)in Av.
cbn[extra.OPT_MMAP]in Av;rewrite Tv in Av;cbn[eval]in Av;rewrite Hv,Sv in Av;injection Av as <-.
unfold lookup_code in Lk;rewrite Cv,Fs in Lk;destruct(_&&_)%bool in Lk;[injection Lk as <- <-|discriminate Lk].
assert(TvName:FLOOKUP(globals v)(strlit "ts")=Some(ValWord tx))by(rewrite Global,FLOOKUP_UPDATE;exact Ts).
pose proof(loaded_journal_slot v tx 48 tab TvName Tv)as Slot.
eexists;exists fin,value,tab;refine(conj Enter(conj Tab(conj eq_refl(conj eq_refl(conj (proj2 Slot)(conj _(conj _ (conj Body (conj Last _))))))))).
- constructor;[exact H|exact Ptr|apply aligned_heap_next|lia| | |exact D|exact B|intros;apply Keep;auto];lazymatch goal with |- _=FLOOKUP(globals s)?k=>change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;reflexivity end.
- intros k Ne;change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;apply Keep;right;exact High.
Qed.

Theorem placed_code_slice {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")codeptr ->has_word s(strlit "code_len")n ->
evaluate(code_slice_install,s)=(None,t) ->
exists en fin val tab,reached code_slice_install s(function_body guestFn_jset)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")hash /\has_word en(strlit "value")hp /\
gas_cell en tx 48=Word tab /\table_heap_frame s en hp (heap_next hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return val),fin) /\state_frame t=state_frame fin.
Proof.
intros M HP Max Ts Hash Code Len Run;destruct(placed_code_slice_high s t hp tx hash codeptr n M HP Max Ts Hash Code Len Run)
as(en & fin & v & tab & V & T & K & N & Slot & Heap & Names & E & Last & _).
exists en,fin,v,tab;auto 12.
Qed.
End Qz1e8a.

Module Qz1e8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qze3 Qz18 Qz4a Qzde Qzf51 Qz1e82 Qz1e85 Qzc14 Qz2dd Qz64 Qz1 Qz8f Qz6e3 Qz64f.
Import asm.
Import Qz1e86.
Import extra.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1e87 Qz1e89 Qz1e8a Qzddd Qz54 Qzd4 Qz2dd Qz1 Qz2ac Qz4f Qz159 Qz4a Qz1e88.
Open Scope N_scope.
Section Updates.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem placed_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back).
apply(Same fin u Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm ltac:(intros k [<-|[<-|[]]];apply G;discriminate) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(placed_code_account c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back).
eapply(Same fin);[exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame Keys Pc) Exec).
Qed.
End Updates.
End Qz1e8b.

Module Qz1e8c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzfbb Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefe Qz64c Qze97 Qz16fc Qz55 Qz54 Qz123d Qz5 Qz81 Qze98 Qze96 Qze1.
Import lemmas.
Import Qz17cc Qzd60 Qzc0c Qz184 Qz6a5 Qz8c5 Qz1542 Qze05 Qz48e Qz48f Qz1218.

Import Qz1be0 Qz2db Qz2f2 Qz332 Qz31b Qz319 Qz31e Qz1646 Qz5be Qz7c1 Qz3ab Qz197 Qz318 Qz44a Qz454 Qz1483 Qz1010 Qz2ac Qze3 Qz81.

Import Qz1e6b Qz15bf Qz874 Qzdcd Qzd52 Qz17ca Qz8b7 Qz4a Qz1e6f Qz1e68 Qzd65 Qzd4 Qz4f5 Qzd62 Qz673 Qzf0d.

Import Qz1e74 Qz1e73 Qz1843 Qz1e8b Qz1e85 Qzddd Qz1e71 Qz1e5a.
Local Abbreviation publish:=(function_body guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Example publish_frontier_checks:check_marks [] publish=true /\writes_other_heap publish=true /\
excludes_site mem_init_mark after_memory_init publish=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition publication_registration {F}(en:state 64 F)written second tx dst key:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
linked_transaction_target en dst /\owned_query 32 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.




Import Qz1e70 Qz1d52 Qz54 Qz1e4a.
End Qz1e8c.

Module Qz1e8d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz1e83 Qz499 Qz467 Qz1884 Qze50 Qz1c7.
Import Qz2c8 Qz496 Qz17b ProtectedGlobal Qz2b5 Qz8c.
Import Qz159 Qz1e84 Qz6e3 Qz679 Qz8f Qz4a Qz4f Qzef6 Qz1285 Qzfd Qz9d Qzf4e Qz184 Qz81 Qz51.
Import lemmas.
Import extra.
Import Qz7 Qz416 Qz414 Qz698 Qz41a Qz697 Qz418 Qz378 Qz16e6 Qzc08 Qzc06 Qze99 Qzebc Qzeed Qz6f5.
Import Qz89.
Import Qz1e85 Qz54 Qz107e.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Lemma keccak_preserves_separate_cell {F} (s t:state 64 F) src len dst st pad out n a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
pose proof(w2n_lt a)as Room.
apply(word_keccak_call_frame s t src len dst st pad out n C St Pad D L As Ap ltac:(lia) ltac:(lia) Fit E (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];destruct Ro;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.

Theorem placed_code_hash_separate {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qz54.state_frame t=Qz54.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (@preserves_key_sound F k 6)deposit_hash_statement (All k K) c u None (path_code _ _ (proj1 M)_ _ At) Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,(Keys _ (or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.

Theorem placed_code_hash {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qz54.state_frame t=Qz54.state_frame fin.
Proof.
intros M HP Max Narg Layout Run.
destruct(placed_code_hash_separate s t hp n st pad frontier ret M HP Max Narg Layout Run)
as(en & fin & Hit & Hash & Len & Names & Ptr & Room & Keys & Dom & Byte & Mem & Updates & Last).
exists en,fin;refine(conj Hit(conj Hash(conj Len(conj Names(conj Ptr(conj Room(conj Keys(conj Dom(conj Byte(conj _ (conj Updates Last))))))))))).
intros addr Low Bound;exact(Mem addr Low(or_introl Bound)).
Qed.
End Qz1e8d.

Module Qz1e8e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qz318 Qz4f Qz41a Qz44f Qz1e Qze3 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz44a Qz44e Qz41a Qz450 Qz0 Qz608 Qz44d.
Import Qz459 Qz5f7 Qz5d5 Qz63 Qz330 Qz3ad Qz454.
Local Definition code_mark(p:prog 64):=match p with
|DecCall k _ f _ (Seq (panLang.Call _ name _) _)=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256")
|_=>false end.
Example early_set_code_exclusion:forallb(excluded_entry code_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_set_code {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site code_mark early_calls a=true ->code_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_set_code_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_set_code_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
code_mark p=true ->reached Qz1e.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_set_code first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_set_code sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_set_code sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.


Corollary reached_set_code_workspace {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz1e.entry_call s(function_body guestFn_set_code)u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof. intros M B Site;exact(source_set_code_workspace s u (function_body guestFn_set_code) M B eq_refl Site). Qed.
End Qz1e8e.

Module Qz1e8f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1e4a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Import Qz1bd4 Qzddd Qz1e5a Qz1e70 Qz61c Qz8a9.

Import Qz1e8c Qz1e85 Qz1e8d Qz1e8e Qz41a Qz44f Qz44e Qz608 Qz44d.
Local Abbreviation code_body:=(function_body guestFn_set_code).
Definition code_family:=Eval vm_compute in grow_preparation 14 [strlit "set_code"].
Definition code_member f:=existsb(fun k=>bool_decide(f=k))code_family.
Example code_avoids_evm:forallb(excluded_entry raises_evm code_member)(functions guestAst)=true /\excludes_site raises_evm code_member code_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1e8f.

Module Qz1e90.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e4a Qz1e5a Qze7f Qz2ac Qz18 Qz81 Qze1 Qze3 Qz31e Qz60c Qz1483 Qz1715 Qz55 Qz54 Qz4f5 Qz56 Qz616 Qz473 Qz1218 Qz1 Qz5 Qz3 Qz17b Qz1010.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only invariant_check bodyof.

Section Query.
Context {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Definition query_call_invariant (allow:funname->bool):=
forall site f xs u b ls rt o t,allow f=true ->reached root en site u ->calls_here site f xs ->
Qz81.entry_call u f xs b ls rt ->P u ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
finish_or_error o ->P t.
Theorem reflected_query_invariant depth:
mapped en ->(forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
query_call_invariant terminal_query ->query_call_invariant(query_check depth).
Proof.
intros M Same Leaves;induction depth as[|depth IH];[exact Leaves|].
intros q f xs u b ls rt o t Ch At Here Ent Inv Ev Good.
destruct(next_query depth f Ch)as[Leaf|Desc];[exact(Leaves q f xs u b ls rt o t Leaf At Here Ent Inv Ev Good)|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Ent)as Id;rewrite <-Id in Desc.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as Full.
set(e:=set_locals ls(dec_clock u))in *;assert(Me:mapped e)by exact Mu.
refine(mapped_lexical_check b e P pure_statement(query_check depth)Me (fun x y _=>Same x y) _ _ Desc o t
(Same u e eq_refl eq_refl eq_refl Inv) Ev ltac:(destruct o;[exact Good|contradiction])).
- intros site Check x r z Path Live Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound site Check x z r(lreach_code _ _ _ _ (proj1 Me)Path)Run)D B Live).
- intros site g args Allow Call x body loc sh r z Path Live Enter Run Flow.
exact(IH site g args x body loc sh r z Allow (reached_trans _ _ _ _ _ _ Full(lreach_reached _ _ _ _ Path))
Call Enter Live Run Flow).
Qed.
End Query.
End Qz1e90.

Module Qz1e91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d77 Qz1dbb Qz1d1d Qz1d1c Qzc09 Qz670 Qzc06 Qz4a Qz1 Qz1c6 Qz4f Qzd4 Qzc08 Qz81 Qze1 Qz1e Qz18 Qzab0 Qz1d53 Qz1483 Qz1010 Qz624 Qz625 Qz1d1a Qz473 Qz5 Qz3.
Import Qz159 Qz31e Qz1d52 Qze98 Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma framed_pair_array_end {F}(s t:state 64 F) written second hp tab:
authorization_tables s written second ->heap_ptr_at s hp ->w2n written<=w2n second ->
(tab=written \/tab=second) ->
(forall c,w2n written<=w2n c ->w2n c+8<=w2n hp ->memory t c=memory s c) ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros(h & a & d & H & A & Cap & G) P Order Which Keep.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Span:forall r,List.In r[auth_row written a;auth_row second d] ->w2n(table_address r)+88<=w2n h).
{ intros r I;exact(proj2(instance_span s h r (table_address r)88(proj1(proj1 G r I))(or_introl(conj eq_refl eq_refl)))). }
assert(Range:w2n written<=w2n tab /\w2n tab+88<=w2n h).
{ destruct Which as[->| ->];split;try lia;[exact(Span _ (or_introl eq_refl))|exact(Span _ (or_intror(or_introl eq_refl)))]. }
apply authorization_array_end_frame;unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.

Theorem recovery_preserves_array_end {F}(start parent gate:state 64 F)site xs written second tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->calls_here site(strlit "recover_authority")xs ->
w2n written<=w2n second ->(tab=written \/tab=second) ->
forall u b ls rt o t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz81.entry_call u(strlit "recover_authority")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Base Root Pre W Zero Here Order Which u b ls rt o t At Pair Ent E Good.
pose proof Pair as(hp & a & d & Ptr & _).
exact(framed_pair_array_end u t written second hp tab Pair Ptr Order Which
(recovery_cells_at_gate start parent gate site xs written second M Base Root Pre W Zero Here
u b ls rt o t hp At Ent Pair Ptr E Good)).
Qed.

Import Qz1e56 Qz1d71 Qz1d73 Qz1d8e Qz1715 Qz60c Qz1483 Qz4f5 Qz55 Qz54 Qz56 Qz1d8f Qz1be0 Qz616.

Theorem selected_key_after_recovery {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site f xs u b ls rt o t,(f=strlit "warm_address" \/f=strlit "validate_authorization_checks") ->
lreach selection_test before site u ->calls_here site f xs ->authorization_tables u written second ->
Qz81.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos Other.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose proof(path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ Select))as Mb.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x tab=authorization_array_end before tab).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Eq Dom Byte Rows)|].
rewrite <-End;apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Final:P chosen).
{ refine(mapped_lexical_check selection_test before P pure_statement selector_writer Mb (fun x y _=>Same x y) _ _ selector_end_quote
None chosen(conj Pair eq_refl)Run Logic.I).
- intros q Leaf x o z Here Live Ev Good;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mb) Here)Ev)D B Live).
- intros q f xs Write Here x b ls rt o z Path (Rows & End) Ent E Good.
unfold selector_writer in Write;apply existsb_exists in Write as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|In].
+ pose proof(join_lexical_paths _ _ _ _ _ _ Select Path)as Full.
split;[|rewrite <-End;exact(recovery_preserves_array_end start parent gate q xs written second tab M Base Root Pre W Zero Here
Order Which x b ls rt o z Full Rows Ent E Good)].
exact(recovery_pair_invocation _ gate q xs written second Mg (eq_trans(path_base_address _ _ _ _ Gate)Base)Order
(recovery_cells_at_gate start parent gate q xs written second M Base Root Pre W Zero Here) x b ls rt o z Full Rows Ent E Good).
+ assert(Kind:g=strlit "warm_address" \/g=strlit "validate_authorization_checks")by(destruct In as[<-|[<-|[]]];auto).
destruct(Other q g xs x b ls rt o z Kind Path Here Rows Ent E Good)as(Rows' & Keep);exact(conj Rows'(eq_trans Keep End)). }
destruct Final as(Final & End);exact(conj Final(selected_key_above_arrays before chosen written second tab key Mb Pair Which K0 Run K Pos End)).
Qed.
End Qz1e91.

Module Qz1e92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d77 Qz1d1d Qz1d1c Qzc09 Qz159 Qz31e Qz81 Qze1 Qz3 Qz5 Qz1d52 Qz18 Qz1483 Qz1010 Qz1d98 Qz1d92 Qz1218 Qz2ac Qzed2 Qz10e4 Qzc08 Qzd5b Qze98 Qzc06 Qz670 Qz5ad Qz473 Qz19d2 Qz1715 Qzab0 Qz1 Qze3 Qze96.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma fixed_row_end {F}(s t:state 64 F) hp top r:
instance_ready s hp r ->instance_ready t top r ->
authorization_array_end t(table_address r)=authorization_array_end s(table_address r).
Proof.
intros R T;unfold authorization_array_end;rewrite(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ R)),
(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ T));reflexivity.
Qed.

Theorem warm_keeps_array_end {F}(parent gate:state 64 F)written second site xs tab:
mapped parent ->lreach deleg_body parent after_set_for gate ->warm_registration parent ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->(tab=written \/tab=second) ->
calls_here site(strlit "warm_address")xs ->
forall u b ls rt o t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz81.entry_call u(strlit "warm_address")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
finish_or_error o ->authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Prefix Reg W S Which Here u b ls rt o t Path(hp & a & d & H & A & Cap & G)Ent E Good.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Ent)as Id.
change(b=function_body guestFn_warm_address)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
destruct(Reg site u xs _ ls rt At Here Ent)as(h & child & warm & Ptr & Max & Ev & Slot & Ready & Peers).
change(heap_ptr_at u h)in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame u e hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
destruct(warm_fixed_peers e t child warm hp written second a d o Mu Ev Slot Ready H A Cap Ge
(Peers gate written second a d Prefix Path W S G) E Good)as(top & Pt & Al & Size & New).
split;[exists top,a,d;auto|].
destruct Which as[->| ->].
- exact(fixed_row_end u t hp top _ (proj1(proj1 G _ (or_introl eq_refl)))(proj1(proj1 New _ (or_introl eq_refl)))).
- exact(fixed_row_end u t hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
Qed.

Import SourceSemantics Parameters.
Import Qz1e Qz1e91 Qz1d8f Qz1d8e Qz624 Qz625.
Theorem selected_key_after_warming {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site xs u b ls rt o t,
lreach selection_test before site u ->calls_here site(strlit "validate_authorization_checks")xs ->authorization_tables u written second ->
Qz81.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Validate.
refine(selected_key_after_recovery start parent gate before chosen written second tab key M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos _).
intros site f xs u b ls rt o t [->| ->] At Here Rows Ent E Good.
- exact(warm_keeps_array_end parent gate written second site xs tab (path_mapped _ _ _ _ M Root) Pre Reg W S Which Here
u b ls rt o t (join_lexical_paths _ _ _ _ _ _ Select At) Rows Ent E Good).
- exact(Validate site xs u b ls rt o t At Here Rows Ent E Good).
Qed.
End Qz1e92.

Module Qz1e93.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz60c Qz479 Qz5f3 Qz365 Qz81 Qze1 Qz31e Qz477 Qz55 Qz5 Qz1010 Qz73 Qz473 Qz478.


Open Scope N_scope.
Import Qz1483 Qz18 Qz2ac Qze3 Qze50.
Local Opaque evaluate guest_table.


Import Qz1e57.
Theorem mapped_setter_prefix {F} root(start:state 64 F)(P:state 64 F->Prop) mark leaf allow:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P q) ->
(forall q f xs,mark q=false ->allow f=true ->calls_here q f xs ->preserves_lexical_invocation root start P q f xs) ->
before_setter mark leaf allow root=true ->forall q t,P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u /\be u=be start /\P u /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y Eq(u & Mu & B & Pu & E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u & Mu & B & Pu & E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
intros q t Init Path Hit;pose proof(lreach_reached _ _ _ _ Path)as Re.
apply(Get t (path_mapped _ _ _ _ M Re)(reached_byte_order _ _ _ _ Re)).
refine(before_setter_sound mark leaf allow root start Lift Same _ _ root Check start q t (lr0 _ _) (Pack start M eq_refl Init) Path Hit).
- intros node Ok x r z At Live E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z (mapped_preserved _ _ _ _ E Mx)(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves node Ok x r z At (Get x Mx B Live) E Flow).
- intros node f xs Off Ok Here x body ls rt r z At Live En E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))
(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls node f xs Off Ok Here x body ls rt r z At (Get x Mx B Live) En E Flow).
Qed.
End Qz1e93.

Module Qz1e94.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1e4a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz8a9 Qz1e90 Qz1d77 Qz1e91 Qz1e92.
Lemma query_leaf_array_end {F}(s t:state 64 F) f args body ls rt r written second tab:
mapped s ->w2n written<=w2n second ->(tab=written \/tab=second) ->terminal_query f=true ->
Qz81.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->
authorization_tables s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros M Order Which Leaf Enter (Sets & Codes & Witness) Pair Run Good.
pose proof(entry_body _ _ _ _ _ _ (proj1 M)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *.
pose proof Pair as(hp & a & d & H & A & Cap & G).
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame s e hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
assert(Fixed:forall top,instance_group t top (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
authorization_array_end t tab=authorization_array_end s tab).
{ intros top New;destruct Which as[->| ->].
- exact(fixed_row_end s t hp top _ (proj1(proj1 G _ (or_introl eq_refl)))(proj1(proj1 New _ (or_introl eq_refl)))).
- exact(fixed_row_end s t hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))). }
unfold terminal_query in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 8 f Reader _ _ _ _ Look e t r (proj1 M)Run)as Data.
apply authorization_array_end_frame;unfold gas_cell;rewrite(f_equal fst Data:memory t=memory e);reflexivity.
- apply bool_decide_spec in Empty;subst f;rewrite acct_empty_query_body in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
+ refine(framed_pair_array_end s t written second hp tab Pair H Order Which _).
intros c L U;exact(empty_account_preserves_older e t hp rv M H Cap Run c ltac:(lia)).
+ change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_acct_empty) e (Raise(strlit "EvmErr")ex)v (proj1 M) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
- unfold query_boundary in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite htab_set_query_body in Id;subst body.
destruct(setter_fixed_peers s t args _ ls rt r written second hp a d M Order H A Cap G Enter (Sets e (reached_root _ _)) Run Good)
as(top & _ & _ & _ & New);exact(Fixed top New).
+ apply bool_decide_spec in Code;subst f;rewrite get_code_query_body in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
* destruct(code_fixed_peers e t hp written second a d rv M Order H A Cap Ge(Codes e hp a d(reached_root _ _)H Ge)Run)
as(top & _ & _ & _ & New);exact(Fixed top New).
* change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_get_code) e (Raise(strlit "EvmErr")ex)v (proj1 M) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
+ apply bool_decide_spec in Ws;subst f;rewrite ws_get_account_optional_query_body in Id;subst body.
refine(framed_pair_array_end s t written second hp tab Pair H Order Which _).
intros c L U;exact(Witness e t hp c r (reached_root _ _)(ex_intro _ hp(ex_intro _ a(ex_intro _ d(conj H(conj A(conj Cap Ge))))))H L U Run Good).
Qed.

Import Qz1e5a.
Theorem query_body_array_end {F} root(en t:state 64 F) written second tab depth r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->(tab=written \/tab=second) ->
invariant_check pure_statement(query_check depth)root=true ->query_layouts root en written second ->
authorization_tables en written second ->evaluate(root,en)=(r,t) ->finish_or_error r ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end en tab.
Proof.
intros M Base Order Which Check Layout Pair Run Good.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x tab=authorization_array_end en tab).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Data Dom Byte Rows)|].
rewrite <-End;apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
assert(Leaves:query_call_invariant root en P terminal_query).
{ intros q f xs u b ls rt o z Leaf At Here Ent (Rows & End) E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as V.
assert(Sub:query_layouts b(set_locals ls(dec_clock u))written second).
{ destruct Layout as(Sets & Codes & Witness);split;[|split].
- intros x X;exact(Sets _ (reached_trans _ _ _ _ _ _ V X)).
- intros x h a d X;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ V X)).
- intros x y h c o' X;exact(Witness _ y h c o'(reached_trans _ _ _ _ _ _ V X)). }
split;[exact(query_leaf_pair u z f xs b ls rt o written second Mu (eq_trans(path_base_address _ _ _ _ At)Base)
Order Leaf Ent Sub Rows E Flow)|].
exact(eq_trans(query_leaf_array_end u z f xs b ls rt o written second tab Mu Order Which Leaf Ent Sub Rows E Flow)End). }
refine(mapped_lexical_check root en P pure_statement(query_check depth) M (fun x y _=>Same x y) _ _ Check r t
(conj Pair eq_refl)Run ltac:(destruct r;[exact Good|contradiction])).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 M)Path) E)D B Live).
- intros q f xs Allow Here x b ls rt o z Path Live Ent E Flow.
exact(reflected_query_invariant root en P depth M Same Leaves q f xs x b ls rt o z Allow
(lreach_reached _ _ _ _ Path) Here Ent Live E Flow).
Qed.

Example validate_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_validate_authorization_checks)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1d8e Qz1e5b Qzcfc Qz3de Qzbcc Qz63.
Theorem registered_selected_key_bound {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
(forall site xs u b ls rt,lreach selection_test before site u ->calls_here site(strlit "validate_authorization_checks")xs ->
Qz81.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
registered_query_body b(set_locals ls(dec_clock u))written second) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Constants Arena Validate.
refine(selected_key_after_warming start parent gate before chosen written second tab key M Base Root Pre Reg W S Zero Select
Order Which Pair K0 Run K Pos _).
intros site xs u b ls rt o t Path Here Rows Ent E Good.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Select Path))as At.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as V.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)At))as U.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ U)Ent)as Id.
pose proof(query_gate_layout start parent gate _ written second (strlit "validate_authorization_checks") b M Base Root Constants Arena Pre W V
ltac:(change(account_query(strlit "validate_authorization_checks")=true);vm_compute;reflexivity) Id
(Validate site xs u b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "validate_authorization_checks")=function_body guestFn_validate_authorization_checks)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
exact(query_body_array_end _ (set_locals ls(dec_clock u)) t written second tab 5 o (path_mapped _ _ _ _ M U)
(eq_trans(path_base_address _ _ _ _ U)Base) Order Which validate_end_quote Layout
(pair_same_data u _ written second Order eq_refl eq_refl eq_refl Rows) E Good).
Qed.
End Qz1e94.

Module Qz1e95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.

Import Qz1d72 Qz1e91 Qz1d77.
Theorem fee_preserves_array_end {F}(en gate:state 64 F) ev written second tab site f xs:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach deleg_body en after_set_for gate ->
w2n written<=w2n second ->(tab=written \/tab=second) ->fee_entry f=true ->
forall u b ls rt r t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz81.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Ev Low Room Prefix Order Which Fee u b ls rt r t Path Pair Enter Run.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 M) delegation_keeps_active At))as G.
assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(allowed_callee _ _ charge_heap_check _ _ _ _ _ _ C Enter Member)as Stable.
pose proof(run_keeps_key _ _ charge_heap_check (_,set_locals ls(dec_clock u)) C Stable _ _ Run)as HPtr.
pose proof Pair as(hp & a & d & Ptr & Al & Max & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite HPtr;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell).
{ intros cell _ Below.
assert(Away:forall i,List.In i [64;72;184;192] ->cell<>(ev+n2w i)%w).
{ intros i In Eq;assert(Small:i<280)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
subst cell;rewrite frame_slot_offset in Below by lia;change(w2n hp<=scratchStart)in Max;lia. }
pose proof(separated_fee_writes u f xs b ls rt ev cell C (eq_trans G Ev) Away Fee Enter)as Safe.
exact(run_memory_cell b (set_locals ls(dec_clock u)) cell C Safe (_,set_locals ls(dec_clock u))(reached_root _ _)(checked_callee u f xs b ls rt C Enter) _ _ Run). }
split;[exact(authorization_tables_frame u t written second hp hp Pair Ptr Top Al ltac:(lia) D B Keep Order)|
exact(framed_pair_array_end u t written second hp tab Pair Ptr Order Which Keep)].
Qed.
End Qz1e95.

Module Qz1e96.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1e4a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz8a9 Qz1e90 Qz1d77 Qz1e91 Qz1e92.

Import Qz1e93 Qz1e94 Qz1d8e Qz1e57 Qz1e95 Qz1e5b Qzcfc Qz3de Qzbcc Qz63.
Example account_exists_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem written_prefix_array_end {F}(start parent gate chosen u:state 64 F) ev written second site (key:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
lreach after_set_for gate valid_authority_body chosen ->w2n written<=w2n second ->
authorization_tables chosen written second ->authorization_array_end chosen written<=w2n key ->
lreach valid_authority_body chosen site u ->inserts_into(strlit "written")site=true ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
(forall q xs x b ls rt,lreach valid_authority_body chosen q x ->calls_here q(strlit "account_exists")xs ->
Qz81.entry_call x(strlit "account_exists")xs b ls rt ->registered_query_body b(set_locals ls(dec_clock x))written second) ->
authorization_tables u written second /\authorization_array_end u written<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W Suffix Order Pair Bound Site Hit Constants Arena Reg.
pose proof(reached_trans _ _ _ _ _ _ Root (lreach_reached _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate (lreach_reached _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x written<=w2n key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Data Dom Byte Rows)|].
assert(Keep:authorization_array_end y written=authorization_array_end x written).
{ apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(mapped_setter_prefix valid_authority_body chosen P (inserts_into(strlit "written")) pure_statement before_written_writer
Mc (fun x y _=>Same x y) _ _ (proj1 authority_setter_prefixes) site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mc)Path) E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path (Rows & End) Ent E Good.
pose proof(join_lexical_paths _ _ _ _ _ _ Suffix Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Full))as ToX.
pose proof(path_mapped _ _ _ _ M ToX)as Mx.
destruct(fee_entry f)eqn:Fee.
+ destruct(fee_preserves_array_end parent gate ev written second written q f xs (path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix Order(or_introl eq_refl)Fee x b ls rt o z Full Rows Ent E)as(Pz & Keep);split;[exact Pz|now rewrite Keep].
+ destruct(arithmetic_reader 8 f)eqn:Read.
* destruct Ent as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_reader_sound 8 f Read _ _ _ _ Look (set_locals ls(dec_clock x)) z o (proj1 Mx)E)D B(conj Rows End)).
* assert(Name:f=strlit "account_exists").
{ unfold before_written_writer in Ok;apply existsb_exists in Ok as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];try reflexivity;vm_compute in Fee,Read;congruence. }
subst f;pose proof(entry_body _ _ _ _ _ _ (proj1 Mx)Ent)as Id.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Full) Here Ent _ _ (reached_root _ _))as V.
pose proof(query_gate_layout start parent gate _ written second (strlit "account_exists") b M Base Root Constants Arena Prefix W V
ltac:(vm_compute;reflexivity) Id (Reg q xs x b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "account_exists")=function_body guestFn_account_exists)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
destruct(query_body_array_end _ (set_locals ls(dec_clock x)) z written second written 5 o Mx (eq_trans(path_base_address _ _ _ _ ToX)Base)
Order (or_introl eq_refl) account_exists_end_quote Layout (pair_same_data x _ written second Order eq_refl eq_refl eq_refl Rows) E Good)
as(Pz & Keep);split;[exact Pz|rewrite Keep;exact End].
Qed.
End Qz1e96.

Module Qz1e97.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1e4a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz8a9 Qz1e90 Qz1d77 Qz1e91 Qz1e92.

Import Qz1e93 Qz1e94 Qz1d8e Qz1e57 Qz1e95 Qz1e5b Qzcfc Qz3de Qzbcc Qz63.

Import Qz1d8f Qz1d6e Qz1e96.
Lemma valid_authority_paths {F} root(gate before chosen:state 64 F) key:
lreach root gate selection_site before ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
lreach root gate selection_test before /\lreach root gate valid_authority_body chosen.
Proof.
intros P Run K NZ;destruct selection_shapes as(_ & _ & _ & _ & Shape & _);rewrite Shape in P.
split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|].
pose proof(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(Guard:eval chosen valid_authority_guard=Some(ValWord(n2w 1))).
{ cbn[valid_authority_guard eval];rewrite K;change(Some(ValWord(if negb(bool_decide(key=n2w 0)) then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
Qed.

Definition loop_query_registration {F}(gate:state 64 F) written second:=
forall q f xs u b ls rt,lreach after_set_for gate q u ->account_query f=true ->calls_here q f xs ->
Qz81.entry_call u f xs b ls rt ->registered_query_body b(set_locals ls(dec_clock u))written second.
End Qz1e97.

Module Qz1e98.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1dbb Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e4b Qz1e4a Qz1e5a Qz1dbd Qz1dbc Qz1d1e Qze7f Qz3de Qzcfc Qzbcc Qz63 Qz3ac Qz333 Qz1e49.
Import Qz1e5b Qz1e71 Qz1e70 Qz1e8f Qz1e8c Qz1e85 Qz1bd2 Qz1e97 Qz1d76 Qz649.
Definition query_evidence F:=prog 64 ->state 64 F ->word 64 ->word 64 ->Prop.
Definition lookup_evidence F:=prog 64 ->state 64 F ->prog 64 ->list(exp 64) ->word 64 ->word 64 ->Prop.
Definition account_query_with {F}(query:query_evidence F) root(gate:state 64 F)site f xs written second:=
forall u b ls rt,lreach root gate site u ->Qz81.entry_call u f xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
query b e written second.

Definition reached_account_query_layouts {F}:=account_query_with (@registered_query_body F).

Local Opaque arithmetic_reader arithmetic_read_only invariant_check guestAst guest_table.
Lemma checked_account_query f:account_query f=true ->query_check 5 f=true.
Proof.
intros Q;unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f.
pose proof query_checks as C;rewrite forallb_forall in C.
apply C;now apply in_map.
Qed.

Definition mutation_guard F:=state 64 F ->word 64 ->Prop ->Prop.
Definition direct_mutation {F}:mutation_guard F:=fun _ _ claim=>claim.
Definition nonce_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz81.entry_call u(strlit "increment_nonce")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).

Definition publication_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz81.entry_call u(strlit "set_code")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e set_code_updates v ->has_word v(strlit "h")hash ->
reached set_code_updates v(function_body guestFn_jset)x ->has_word x(strlit "key")hash ->
gas_cell x tx 48=Word tab ->guard x written(publication_registration x written second tx tab hash)) /\
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).





Lemma remaining_writer_name f:authorization_writer f=true ->fee_entry f=false ->account_query f=false ->
f<>strlit "warm_address" ->bool_decide(f=strlit "get_code")=false ->bool_decide(f=strlit "htab_set")=false ->
bool_decide(f=strlit "recover_authority")=false ->bool_decide(f=strlit "increment_nonce")=false ->f=strlit "set_code".
Proof.
intros W;unfold authorization_writer in W;apply existsb_exists in W as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
repeat destruct K as[<-|K];try contradiction;vm_compute;intuition congruence.
Qed.

Definition writer_inputs_with {F}(guard:mutation_guard F)(lookup:lookup_evidence F)(query:query_evidence F)(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
forall site f xs,authorization_writer f=true ->fee_entry f=false ->calls_here site f xs ->
f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code") then lookup after_set_for gate site xs written second
else if bool_decide(f=strlit "htab_set") then True
else if bool_decide(f=strlit "recover_authority") then True
else if account_query f then account_query_with query after_set_for gate site f xs written second
else if bool_decide(f=strlit "increment_nonce") then nonce_with guard query after_set_for gate site xs written second
else publication_with guard query after_set_for gate site xs written second.




Example no_loop_get_account:allcalls(strlit "get_account")after_set_for=[].
Proof. vm_compute;reflexivity. Qed.
End Qz1e98.

Module Qz1e99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1c3 Qz17c Qz318 Qz32a Qz3ad Qz6ad Qz876 Qz18 Qze1 Qz81 Qze3 Qz1e Qz6ac Qz600 Qz8e6 Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Import Qz1db5 Qz1d4b Qz1d4c Qz1e2f Qz1e4c Qz1e4b Qz1d1d Qz1d1c Qz1d52 Qz19d2 Qz1d91 Qzab0 Qz1e51 Qzdef Qzf0d Qzd52 Qzd54 Qz3ac Qz333 Qz450 Qz23 Qz8f2 Qz31f Qzcca Qz8eb Qz1d56 Qz1010 Qz3ad Qz18 Qzdf7 Qzd65 Qz670 Qzc08 Qz8b7.
Import Qz1e52 Qz1 Qz101e Qz4f Qz31e.
Local Opaque evaluate guest_table guestAst before_cut constructor_binding.
Import Qz1e53 Qz1e6f Qz15bf Qz1e8c Qz1e70 Qzd62 Qz1e68 Qz1783 Qz1785 Qz15bc Qz1843 Qz673 Qze97 Qz378.
Lemma initialized_mutation_journal {F}(start en gate u:state 64 F)written p log:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
creation_journal_names u log /\w2n log+journal_bytes<=w2n written.
Proof.
intros M Base Root Prefix W Here J.
destruct(written_storage_key start en gate written M Base Root Prefix W)as(st & key & j & Visit & Path & _ & Initial & _ & Old).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
assert(Keep:forall k,fixed_journal_global k ->FLOOKUP(globals u)k=FLOOKUP(globals st)k).
{ intros k [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ (path_code _ _ (proj1 M) _ _ Visit) Stable Full)). }
destruct journal_globals_fixed as(Journal & Capacity).
rewrite(Keep _ Journal),Initial in J;injection J as <-.
destruct(initialized_tail_journal start st M Base Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
split;[unfold creation_journal_names;rewrite(Keep _ Journal),(Keep _ Capacity);auto|exact Old].
Qed.

Lemma layout_registered_heap {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first(other_segments owns [auth_row written a;auth_row second d])
packet(w2n stop-w2n packet).
Proof.
intros Layout hp a d Ptr Pair;split.
- exact(layout_owns_authorization_pair u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- destruct Layout as(h & aa & dd & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
destruct Scan as(T & h0 & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & ((Packet & _) & _) & IX).
exists h0,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.

Lemma extended_query size (owns:word 64->N->Prop) peers key:
owned_query size owns key ->owned_query size(other_segments owns peers)key.
Proof.
intros(Fit & Words);split;[exact Fit|intros c At].
destruct(Words c At)as(b & n & O & Cell);exists b,n;split;[left;exact O|exact Cell].
Qed.

Theorem layout_commit_registration {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate(function_body guestFn_modify_state_commit)u ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
Qz1e68.commit_rows u tx fence ->has_word u(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
commit_registration u written second.
Proof.
intros M Base Root Prefix W At Layout Rows Key Owned Regions Room J Geometry hp a d Ptr Pair.
destruct(initialized_mutation_journal start en gate u written _ log M Base Root Prefix W At J)as(Names & Old).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(other_segments owns [auth_row written a;auth_row second d]),key.
split;[exact(layout_registered_heap u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Rows|split;[exact Key|split;[apply extended_query;exact Owned|]]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Room|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.




Theorem layout_registered_code_rows {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
registered_code_rows u written second a d.
Proof.
intros Layout Regions hp a d Ptr Pair.
exists bs,tx,msg,fence,first,(other_segments owns [auth_row written a;auth_row second d]).
split;[exact(layout_owns_authorization_pair u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exists 64;split;[lia|left;apply Regions;left;apply Qzdef.active_key_region]|].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
End Qz1e99.

Module Qz1e9a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1dbb Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e4b Qz1e4a Qz1e5a Qz1dbd Qz1dbc Qz1d1e Qze7f Qz3de Qzcfc Qzbcc Qz63 Qz3ac Qz333 Qz1e49.
Import Qz1e5b Qz1e71 Qz1e70 Qz1e8f Qz1e8c Qz1e85 Qz1bd2 Qz1e97 Qz1d76 Qz649.
Import Qz1e98 Qz1e53 Qze05.
Definition lookup_row_inputs {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz81.entry_call u(strlit "get_code")xs b ls rt ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->registered_code_rows(set_locals ls(dec_clock u))written second a d.
Definition query_row_inputs {F} b(e:state 64 F)written second:=
(forall v,reached b e(function_body guestFn_htab_set)v ->query_setter_registration v written second) /\
(forall v hp a d,reached b e(function_body guestFn_get_code)v ->heap_ptr_at v hp ->
instance_group v hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->registered_code_rows v written second a d).
Import Qz1e99 Qz1e6f Qzd52.
Definition initialized_journal_at {F}(s:state 64 F)(written:word 64):=
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
creation_journal_names s log /\ w2n log+journal_bytes<=w2n written.
Definition mutation_from_journal {F}:mutation_guard F:=fun s written claim=>initialized_journal_at s written ->claim.
Definition physical_writer_inputs {F}:=writer_inputs_with (@mutation_from_journal F) (@lookup_row_inputs F)(@query_row_inputs F).
Local Opaque evaluate arithmetic_reader bodyof guestAst guest_table.
End Qz1e9a.

Module Qz1e9b.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qz144e Qz101e Qz1011 Qz150 Qz2ac Qzcde Qz55 Qz4f5 Qz81 Qze1 Qz5 Qz3 Qz1010 Qz1218 Qz1019 Qzcdf Qz16a Qz173 Qz8c3 Qz10ff Qze3 Qz18 Qz9d Qz159 Qz40 Qz67 Qz6a4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz123d Qz1e4f Qzc08 Qz8c2 Qz1d4a Qz31e Qzdee Qzf0d Qze98 Qz159 Qz1270 Qze97 Qz8c5 Qzd60 Qz8d8 Qz1c3 Qzefe Qz4a Qz670 Qz8c Qzd4 Qz184 Qz2ac Qz6a5 Qz1 Qz4f Qzd64 Qzddd Qzc0c Qz17ca Qz8b7 Qzd62.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz10d5 Qz15c5 Qz1321 Qz8f2 Qz19d2 Qz1d1c Qzc09 Qzd5b Qz1d1d Qz19a9 Qz1e2d Qz1e53 Qz1e4b Qz1d91.

Import SourceSemantics Parameters.
Import Qz1e54 Qz6ad Qz876 Qz17c Qz1e Qz1d52 Qz450 Qz23 Qzab0 Qz1d54 Qz8f2 Qz6ac.

Import Qz1e58 Qz1e59 Qz1e4a Qz1218 Qz1e4d Qz1e9a Qz15b0.

Definition query_reader_inputs {F} root(e:state 64 F)written second:=
(forall g u,In g account_mark_names ->reached root e(bodyof g)u ->query_setter_registration u written second) /\
(forall u hp a d,reached root e getcode u ->heap_ptr_at u hp ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->registered_code_rows u written second a d).

Lemma query_local_frame {F}(s:state 64 F)ls written second:
query_setter_registration s written second ->query_setter_registration(set_locals ls(dec_clock s))written second.
Proof.
intros Rows hp a d H Group;set(e:=set_locals ls(dec_clock s))in *.
assert(G0:instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame e s hp hp _ _ Group (N.le_refl _) eq_refl eq_refl);reflexivity. }
destruct(Rows hp a d H G0)as(bs & tx & msg & fence & first & owns & Tables & Cover).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
pose proof Tables as(top & os & fs & ws & P & Al & Cap & _).
apply(reserved_tables_across_older_frame s e bs tx msg fence first top top owns Tables P P Al ltac:(lia));reflexivity.
Qed.

Theorem reader_inputs_supply_query input ctxt s0 k en gate written second f e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
w2n written<=w2n second ->reached after_set_for gate(bodyof f)e ->account_query f=true ->
query_reader_inputs(bodyof f)e written second ->query_row_inputs(bodyof f)e written second.
Proof.
intros D start Root Pre W Order Visit Q (Accounts & Codes);split;[|exact Codes].
assert(C:code e=guest_table)by exact(path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)Visit))).
intros v Hit;destruct(query_setter_reader f e v Q C Hit)as(q & u & xs & ls & (At & Here & ->) & [Acct|Code]).
- destruct Acct as(g & Name & Entry);exact(query_local_frame u ls written second (Accounts g u Name Entry)).
- destruct Code as(getter & Enter & Path).
refine(code_query_registration input ctxt s0 k en gate written second getter q u xs ls D Root Pre W Order
(reached_trans _ _ _ _ _ _ Visit Enter) Path Here _).
intros hp a d H G;exact(Codes getter hp a d Enter H G).
Qed.
End Qz1e9b.

Module Qz1e9c.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qz144e Qz101e Qz1011 Qz150 Qz2ac Qzcde Qz55 Qz4f5 Qz81 Qze1 Qz5 Qz3 Qz1010 Qz1218 Qz1019 Qzcdf Qz16a Qz173 Qz8c3 Qz10ff Qze3 Qz18 Qz9d Qz159 Qz40 Qz67 Qz6a4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz123d Qz1e4f Qzc08 Qz8c2 Qz1d4a Qz31e Qzdee Qzf0d Qze98 Qz159 Qz1270 Qze97 Qz8c5 Qzd60 Qz8d8 Qz1c3 Qzefe Qz4a Qz670 Qz8c Qzd4 Qz184 Qz2ac Qz6a5 Qz1 Qz4f Qzd64 Qzddd Qzc0c Qz17ca Qz8b7 Qzd62.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz10d5 Qz15c5 Qz1321 Qz8f2 Qz19d2 Qz1d1c Qzc09 Qzd5b Qz1d1d Qz19a9 Qz1e2d Qz1e53 Qz1e4b Qz1d91.

Import SourceSemantics Parameters.
Import Qz1e54 Qz6ad Qz876 Qz17c Qz1e Qz1d52 Qz450 Qz23 Qzab0 Qz1d54 Qz8f2 Qz6ac.

Import Qz1e58 Qz1e59 Qz1e4a Qz1218 Qz1e4d Qz1e9a Qz15b0.

Import Qz1e9b Qze7f Qz1e98 Qz1d72 Qz1d6f Qz1d98 Qz1e99 Qz16af Qz8b7 Qzd65 Qze97.
Definition gate_reader_inputs {F}(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->query_reader_inputs after_set_for gate written second.
End Qz1e9c.

Module Qz1e9d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qzfd Qz414 Qz9d.
Import Qz1313 Qze4 Qz1c5 Qzd1 Qz2b4 Qz7 Qz40.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,
has_word s(strlit "out_size")size /\(size=n2w 0 \/exists base off,
eval s(gas_load(strlit "ev")24)=Some(ValWord base) /\has_word s(strlit "out_start")off /\
w2n(base+off)%w+w2n size<=w2n rec).
Lemma copied_message_output {F}(s t:state 64 F) ev rec tail:
code s=guest_table ->separated_records ev rec tail ->output_window s rec ->
evaluate(cleanup_copy,s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo (size & Size & Window) Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & u & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");child_gas_load 128]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Mem:memory st=memory s) by exact(f_equal (@memory 64 F) Same).
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:has_word st(strlit "actual")actual) by(unfold has_word,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual<=w2n size) by(unfold actual;rewrite selected_nat;apply N.le_min_l).
rewrite evaluate_eqn in Body;cbn [evaluate_body eval] in Body;rewrite A in Body;cbn [ValWord word_cmp] in Body.
destruct(decide(actual=n2w 0)) as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;injection Body as <-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false) by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base & off & Base & Off & W)].
+ rewrite Z in Bound;change(w2n actual<=0) in Bound;exfalso;apply NZ;rewrite <-(n2w_w2n actual);f_equal;lia.
+ assert(Here:has_word st(strlit "out_start")off) by(unfold st,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base)) by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=guest_table) by(change(code(state_frame st)=guest_table);rewrite Fr;exact C).
pose proof(sum_of_loads st (gas_load(strlit "ev")24)(Var Local(strlit "out_start")) base off Bs Here) as Dst.
intros a I;change(memory u a=memory s a);rewrite <-Mem.
apply(return_copy_preserves_meter st u ev rec tail _ (gas_load(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w (w2n actual) Cs Geo Dst);[rewrite n2w_w2n;exact A|lia|exact Body|exact I].
Qed.
End Qz1e9d.

Module Qz1e9e.
Import Qz1bcd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qzfd Qz414 Qz9d.
Import Qz1313 Qz7 Qz40.
Import Qz1e9d Qz2b4 Qz1bca Qze4 Qz1c5 Qzd1 Qz54.
Import Qz1011 Qz101e Qz1bcc Qz1010.
(* finish_child's own copy memcpy([ev+24]+out_start,[ev+144],actual), actual=min(out_size,[child+128]): every memcpy site of
   finish_child lies inside cleanup_copy, and there output_window (out_size=0, or [ev+24]+out_start+out_size<=rec) bounds it. *)
Definition copy_call:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")
[Op asm.Add[gas_load(strlit "ev")24;Var Local(strlit "out_start")];gas_load(strlit "ev")144;Var Local(strlit "actual")].
Lemma cc_eq:cleanup_copy=DecCall(strlit "actual")One(strlit "min")[Var Local(strlit "out_size");child_gas_load 128]
(If(Cmp NotEqual(Var Local(strlit "actual"))(panLang.Const(n2w 0)))copy_call panLang.Skip).
Proof. reflexivity. Qed.

Lemma cleanup_memcpy_operands {F}(s u:state 64 F) q args size:
code s=guest_table ->has_word s(strlit "out_size")size ->
lreach cleanup_copy s q u ->calls_here q(strlit "memcpy")args ->
forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->
exists len,eval s(child_gas_load 128)=Some(ValWord len) /\
w2n n=N.min(w2n size)(w2n len) /\0<w2n n /\
forall base off,eval s(gas_load(strlit "ev")24)=Some(ValWord base) ->
has_word s(strlit "out_start")off ->d=(base+off)%w.
Proof.
intros C Size R Here.
rewrite cc_eq in R.
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & val & z & En & Call & Sh & R1)];[notsite Here|].
pose proof En as(vs & Args & Look & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:FLOOKUP(locals st)(strlit "actual")=Some(ValWord actual))by(unfold st;exact(setv_here _ _ _)).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite selected_nat;reflexivity).
destruct(lreach_if _ _ _ _ _ _ R1)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply lreach_leaf in Rb;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
change(lreach copy_call st q u)in Rb;unfold copy_call in Rb;apply lreach_plain2 in Rb;destruct Rb as(-> & ->).
cbn[calls_here]in Here;destruct Here as[_ <-].
intros d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1 & _ & A3).
cbn[eval]in A3;rewrite A in A3;injection A3 as <-.
exists len;split;[reflexivity|split;[exact Bound|split]].
- destruct(N.eq_dec(w2n actual)0)as[Zero|Pos];[|lia].
assert(A0:actual=n2w 0)by(rewrite <-(n2w_w2n actual),Zero;reflexivity).
cbn[eval]in Gw;rewrite A,A0 in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz.
- intros base off Base Off.
assert(Ho:has_word st(strlit "out_start")off)by(unfold st,has_word;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base))by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
pose proof(sum_of_loads st(gas_load(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Ho)as Dst;rewrite Dst in A1;now injection A1.
Qed.

Theorem cleanup_bulk {F}(s u:state 64 F) q f args rec:code s=guest_table ->output_window s rec ->
lreach cleanup_copy s q u ->calls_here q f args ->bulk_f f=true ->bulk_below u f args rec.
Proof.
intros C(size & Size & Window) R Here Bf.
destruct(bulk_cases f Bf)as[->| ->];[exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(cleanup_memcpy_operands s u q args size C Size R Here d src n Av)as(len & _ & Min & Pos & Dst).
destruct Window as[->|(base & off & Base & Off & Bound)].
- change(w2n(n2w 0:word 64))with 0 in Min;lia.
- rewrite(Dst base off Base Off);lia.
Qed.
Ltac skipseq P R Here:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[?Rl|(?w & ?Ew & P' & R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(allcalls_reach _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Import Qz48c Qz494 Qz2b2.
Local Opaque evaluate guest_table guestAst.
Lemma cleanup_message_arm {F} (ds s:state 64 F):
evaluate(If(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0))) failed_message_arm returned_message_arm,ds)=(None,s) ->
exists arm,(arm=failed_message_arm \/ arm=returned_message_arm) /\evaluate(arm,ds)=(None,s).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval ds _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))in Run;eauto.
Qed.

Lemma global_assign_view {F} key e(s t:state 64 F):
evaluate(Assign Global key e,s)=(None,t) -> memory t=memory s /\ locals t=locals s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-;split;reflexivity|discriminate].
Qed.
Lemma skipped_creation_identity {F} (s mid:state 64 F) w:
eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=false ->evaluate(creation_finish_prefix,s)=(None,mid) ->mid=s.
Proof.
intros Test Message Run;apply Bool.negb_false_iff in Message;apply bool_decide_spec in Message;subst w.
set(yes:=match creation_finish_prefix with If _ a _=>a|_=>panLang.Skip end).
pose proof(if_zero_enter _ yes panLang.Skip s mid None Test Run)as Skip.
rewrite evaluate_eqn in Skip;injection Skip as <-;reflexivity.
Qed.
Lemma switched_parent_binding {F}(en:state 64 F) actual ch value rec parent:
eval en(Var Global(strlit "cur_cont"))=Some actual ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell en rec 0=panSem.Word parent ->
eval(set_var(strlit "child")ch(set_var(strlit "rec")actual en))(read_record 0)=Some value ->value=ValWord parent.
Proof.
intros R Cur Cell Read;change(FLOOKUP(globals en)(strlit "cur_cont")=Some actual)in R;rewrite Cur in R;injection R as <-.
lazymatch type of Read with eval ?st _ = _ => apply(record_value st rec 0 parent value);[|exact Cell|exact Read] end.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma switch_sets_parent {F}(sn mid ds:state 64 F) e parent:
has_word sn(strlit "parent")parent ->
evaluate(Assign Global(strlit "ev")(Var Local(strlit "parent")),sn)=(None,mid) ->
evaluate(Assign Global(strlit "cur_cont")e,mid)=(None,ds) ->
FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent).
Proof.
intros Par A B;rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;rewrite Par in A.
destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval _ e)as[v|]in B;[|discriminate].
destruct(is_valid_value _ _ _ _)in B;[injection B as <-|discriminate].
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Ltac keepseq P R Here E:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[?Rl|(?w & E & P' & R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(allcalls_reach _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Lemma finish_copy_arm_parent {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists ds arm s,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
memory ds=memory e /\(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\(arm=failed_message_arm \/arm=returned_message_arm) /\ evaluate(arm,ds)=(None,s) /\
lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros R Here.
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rl2 Here)as I;vm_compute in I;exact I. }
lazymatch type of Arm with evaluate(_,?ds)=_ =>
destruct(cleanup_message_arm ds w3z Arm)as(arm & Which & Run);
exists ds,arm,w3z;split;[exact P|split;[|split;[|exact(conj Which(conj Run(conj P3 R3)))]]] end.
all:destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
all:destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).

all:pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
all:cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
all:lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
- now rewrite Mrec,Mev,Same.
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

Lemma finish_copy_arm_memory {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists ds arm s,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
memory ds=memory e /\ (arm=failed_message_arm \/arm=returned_message_arm) /\ evaluate(arm,ds)=(None,s) /\
lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros Site Here;destruct(finish_copy_arm_parent e u q args Site Here)
as(ds & arm & s & D & Mem & _ & Which & Run & Scope & Copy);exists ds,arm,s;auto 8.
Qed.

Lemma finish_to_cleanup {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists s,lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros Site Here;destruct(finish_copy_arm_memory e u q args Site Here)
as(ds & arm & s & _ & _ & _ & _ & Scope & Copy);now exists s.
Qed.
(* finish_child's memcpy sites from the entry e, given lead's output_windows at the entry (every reached cleanup_copy
   state has the output window against rec). *)



Import Parameters.
Import Qz1314 Qz1714.
End Qz1e9e.

Module Qz1e9f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1b6b Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* L1 lexical transport: every stack_push site of finish_child in the message branch is the push of one of the two
   message arms, reached from the dispatch state after the arm's prefix callees. *)
Lemma call_leaf {F} o f xs(s u:state 64 F) q:lreach(panLang.Call o f xs)s q u ->
match o with Some(_,Some _)=>False|_=>True end ->q=panLang.Call o f xs /\u=s.
Proof.
intros R H;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & _)];[exact E|exfalso].
inversion L;subst;exact H.
Qed.
Lemma global_assign_keys {F} key ex(s t:state 64 F):evaluate(Assign Global key ex,s)=(None,t) ->
(exists v,eval s ex=Some v /\FLOOKUP(globals t)key=Some v) /\(forall k,k<>key ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s ex)as[v|]eqn:V in Run;[|discriminate].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate].
split;[exists v;split;[exact V|cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]]|].
intros k N;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst;contradiction|reflexivity].
Qed.

Definition message_push_prefix {F}(ds u:state 64 F):=
(exists a b c,evaluate(rollback_child_call,ds)=(None,a) /\evaluate(child_merge_call,a)=(None,b) /\
evaluate(refund_if_charged,b)=(None,c) /\evaluate(message_set_retdata,c)=(None,u)) \/
(exists a,evaluate(incorporate_success_call,ds)=(None,a) /\evaluate(message_set_retdata,a)=(None,u)).

Lemma finish_push_message {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
message_push_prefix ds u.
Proof.
intros R Here.
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold message_push_prefix.
+ left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_ & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
+ right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(x & Ex & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra2 Logic.I)as(_ & ->).
exists a;split;[exact Ea|exact Ex].
Qed.

Import Qz2ac Qze3.
Lemma placed_stack_frame {F}(s t:state 64 F) ev:memory t=memory s ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->placed_stack s ev ->placed_stack t ev.
Proof.
intros Mem Fp Sp(base & sp & cap & fp & top & C8 & C16 & C232 & Rest).
exists base,sp,cap,fp,top;unfold gas_cell in *;rewrite Mem,Fp,Sp;auto.
Qed.

(* L1 at the message-arm push sites: the active frame is the parent and its stack is writable.  Entry facts at the
   finish_child entry e; the rollback frame and the success frame (with the heap bound after it) stay explicit. *)





Theorem message_push_writable_room {F}(e u:state 64 F) q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
return_room e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent prev)by exact(room_memory e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_room ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea) Acc Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_room ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
Qed.

Theorem message_push_writable_keys {F}(e u:state 64 F) q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
return_room e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent prev)by exact(room_memory e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_room ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Evds Kf Ea) Acc Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Evds Kf Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_room ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
Qed.
End Qz1e9f.

Module Qz1ea0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz16f3 Qz1713 Qz1711 Qz1681 Qz479 Qz477 Qz473 Qz8b1 Qz2c2 Qz1 Qz5 Qz3 Qz81 Qze1 Qz2ac Qz18 Qz1576 Qzdde Qz17c Qzd52 Qz1ba Qzd4 Qz1a9 ProtectedGlobal Qz1710 Qz170f Qz150a Qz31e Qzd65 Qz8b7 Qz2c8 Qze67 Qze7a Qz101f Qz3de Qz4f5 Qz159 Qz4f Qz184 Qz54 Qzde.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz378 Qz14a Qzd87 Qzdb0 Qz6f5 Qz1717 Qz1722 Qz1723 Qz1336 Qz1719 Qz8c.
Import Qz1c5 Qze0 Qz55 Qz1b39 Qze89 Qz318 Qz17c Qze78 Qz1218 Qz46c Qz150a Qz1713 Qz81.
(* P5 child catch: finish_child raises EvmErr only after it switched to the parent frame, so the catch sees the parent layout. *)
Import Qz1010 Qz1b3c Qze3 Qz1b3a Qz148 Qz467 Qz42 Qz1b3b Qz1263.
Import lemmas.
(* P5 child catch: switch_geometry from the finish_child entry facts. *)
Import Qz1b3d Qz31e.
(* P5 child sites: lexical reach stays among the lexical subterms; finish_child never calls frame_exception lexically. *)
Fixpoint lsub(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>lsub b
| Seq a b|If _ a b=>lsub a++lsub b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>lsub h
| _=>[] end.
Lemma lsub_closed:forall root p,List.In p(lsub root) ->forall r,List.In r(lsub p) ->List.In r(lsub root).
Proof.
fix IH 1;intros root p I r J.
destruct root as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[lsub]in I|-*;destruct I as[<-|I];try exact J;right;try contradiction.
- exact(IH b p I r J).
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- exact(IH b p I r J).
- destruct o as[[d[[t[k h]]|]]|];try contradiction;exact(IH h p I r J).
- exact(IH b p I r J).
Qed.
Lemma head_in p:List.In p(lsub p).
Proof. destruct p;left;reflexivity. Qed.
Lemma lchild_sub {F} p(s:state 64 F) q u:lchild p s q u ->List.In q(lsub p).
Proof.
intros L;destruct L;cbn[lsub];first[left;reflexivity|right;
first[exact(head_in _)|apply in_or_app;left;exact(head_in _)|apply in_or_app;right;exact(head_in _)
|destruct(negb _);apply in_or_app;[left|right];exact(head_in _)]].
Qed.
Lemma lreach_sub {F} root(start u:state 64 F) q:lreach root start q u ->List.In q(lsub root).
Proof.
intros R;induction R as[|p s q u R IH L];[destruct root;left;reflexivity|].
exact(lsub_closed root p IH q(lchild_sub p s q u L)).
Qed.
Definition calls_exception(p:prog 64):bool:=match p with
| panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "frame_exception") |_=>false end.
Example finish_no_exception_call:forallb(fun p=>negb(calls_exception p))(lsub(function_body guestFn_finish_child))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_exception_unreached {F}(fin u:state 64 F) q args:
lreach(function_body guestFn_finish_child)fin q u ->calls_here q(strlit "frame_exception")args ->False.
Proof.
intros R H;pose proof(lreach_sub _ _ _ _ R)as I.
pose proof finish_no_exception_call as All;rewrite forallb_forall in All;specialize(All q I).
destruct q;cbn[calls_here]in H;try contradiction;destruct H as[-> _];cbn[calls_exception]in All;
rewrite(proj2(bool_decide_spec _)eq_refl)in All;discriminate All.
Qed.
End Qz1ea0.

Module Qz1ea1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz2b4 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The lexical dispatch state of finish_child is unique, and when cleanup_copy is reached it is the message-branch
   dispatch.  This turns the Keep premise of saved_finish_copy_above / initialized_finish_copy into frame facts at the
   one actual dispatch state. *)
Fixpoint psize(p:prog 64):N:=match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>1+psize b
| Seq a b|If _ a b=>1+psize a+psize b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>1+psize h
| _=>1 end.
Lemma lsub_size:forall p r,List.In r(lsub p) ->psize r<=psize p.
Proof.
fix IH 1;intros p r I.
destruct p as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[lsub]in I;destruct I as[<-|I];try lia;try contradiction.
- pose proof(IH b r I);cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
- destruct o as[[d[[t[k h]]|]]|];try contradiction;pose proof(IH h r I);cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
Qed.
Lemma no_reach {F} X(s u:state 64 F) q:N.ltb(psize X)(psize q)=true ->~lreach X s q u.
Proof. intros L R;apply N.ltb_lt in L;pose proof(lsub_size X q(lreach_sub X s u q R));lia. Qed.
Ltac szdiff E:=apply(f_equal psize)in E;vm_compute in E;discriminate E.
Ltac dstep P R1 R2:=
let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let v:=fresh "v" in let v':=fresh "v" in
let E:=fresh "E" in let E':=fresh "E" in let Hv:=fresh "Hv" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R1)as[(E & _)|(v & E & P1 & Ra)];[exfalso;szdiff E|];
destruct(tdecl _ _ _ _ _ _ _ _ _ P R2)as[(E' & _)|(v' & E' & _ & Rb)];[exfalso;szdiff E'|];
rewrite E in E';injection E' as Hv;subst v';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Ltac sstep P R1 R2:=
let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let w:=fresh "w" in let w':=fresh "w" in
let E:=fresh "E" in let E':=fresh "E" in let Rl:=fresh "Rl" in let Hw:=fresh "Hw" in
destruct(tseq _ _ _ _ _ _ _ P R1)as[(E & _)|[Rl|(w & E & P1 & Ra)]];
[exfalso;szdiff E|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];
destruct(tseq _ _ _ _ _ _ _ P R2)as[(E' & _)|[Rl|(w' & E' & _ & Rb)]];
[exfalso;szdiff E'|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];
rewrite E in E';injection E' as Hw;subst w';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.

Theorem dispatch_unique {F}(e d1 d2:state 64 F):
lreach(function_body guestFn_finish_child)e finish_dispatch d1 ->lreach(function_body guestFn_finish_child)e finish_dispatch d2 ->d1=d2.
Proof.
intros R1 R2.
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R1,R2;cbn[guestFn_finish_child body]in R1,R2.
match type of R1 with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 dstep P R1 R2.
do 3 sstep P R1 R2.
destruct(tseq _ _ _ _ _ _ _ P R1)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(tseq _ _ _ _ _ _ _ P R2)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
Qed.

(* Reaching cleanup_copy passes through a message-branch dispatch state: entry memory, ev = parent, the other globals
   of the entry, and a word in cur_cont. *)
Lemma finish_min_message {F}(e s:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q s ->calls_here q(strlit "min")args ->
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof.
intros R Here.
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as((cv & Cv & Cc) & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- destruct(scalar_load_word _ _ _ Cv)as(cw & ->);exists cw;exact Cc.
Qed.
Corollary finish_cleanup_message {F}(e s:state 64 F):
lreach(function_body guestFn_finish_child)e cleanup_copy s ->
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof. intros R;refine(finish_min_message e s _ _ R _);rewrite cc_eq;split;reflexivity. Qed.

(* The Keep premise of saved_finish_copy_above / initialized_finish_copy, from entry facts at fin plus the two
   explicit callee frames at the actual dispatch (rollback rows; incorporate_on_success with its heap bound). *)





Theorem saved_keep_room {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->gas_cell fin rec0 0=panSem.Word parent0 ->
frame_record parent0 ->placed_stack fin parent0 ->
return_room fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(finish_cleanup_message fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(dispatch_unique fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold active_child in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Dispatch))as Ms.
assert(Pds:placed_stack ds parent0)
by(apply(placed_stack_frame fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent0 prev)by exact(room_memory fin ds parent0 prev Mem Room).
assert(St:startup_stack ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd) Pds))).
destruct Which as[->| ->].
- exact(failed_arm_buffer_room ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ra) Run 24 ltac:(unfold buffer_offset;auto)).
- exact(returned_arm_buffer_room ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ra) Run 24 ltac:(unfold buffer_offset;auto)).
Qed.

Theorem saved_keep_keys {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->gas_cell fin rec0 0=panSem.Word parent0 ->
frame_record parent0 ->placed_stack fin parent0 ->
return_room fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(finish_cleanup_message fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(dispatch_unique fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold active_child in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Dispatch))as Ms.
assert(Pds:placed_stack ds parent0)
by(apply(placed_stack_frame fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent0 prev)by exact(room_memory fin ds parent0 prev Mem Room).
assert(St:startup_stack ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd) Pds))).
destruct Which as[->| ->].
- exact(failed_arm_buffer_room ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ev0 Kf Ra) Run 24 ltac:(unfold buffer_offset;auto)).
- exact(returned_arm_buffer_room ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ev0 Kf Ra) Run 24 ltac:(unfold buffer_offset;auto)).
Qed.
End Qz1ea1.

Module Qz1ea2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz2b4 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd4 Qzd2 Qzde Qz8b1 Qz31e Qze6f Qze6b Qz18 Qze93 Qz2c2 Qz159 Qz5 Qz3 Qz81 Qz2dd Qz1 Qz2ac Qze3 Qz1c5 Qz6f5 Qz12c1.
Open Scope N_scope.
Import Qz1ea1 Qzef6 Qz1336 Qz131a Qzf4e Qz1338 Qz486 Qz8f Qzc Qz10 Qzebc Qzc08 Qze9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The child local at the lexical dispatch state is the entry's ev. *)
Ltac d1 P R:=let P1:=fresh "P" in let R1:=fresh "R" in let v:=fresh "v" in let E:=fresh "Ev" in let E0:=fresh "E" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(E0 & _)|(v & E & P1 & R1)];[exfalso;szdiff E0|];clear P R;rename P1 into P;rename R1 into R.
Ltac s1 P R E:=let P1:=fresh "P" in let R1:=fresh "R" in let w:=fresh "w" in let E0:=fresh "E" in let Rl:=fresh "Rl" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(E0 & _)|[Rl|(w & E & P1 & R1)]];
[exfalso;szdiff E0|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];clear P R;rename P1 into P;rename R1 into R.
Lemma dispatch_child {F}(e ds:state 64 F):lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
FLOOKUP(locals ds)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(_ & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(_ & Lev).
rewrite Lrec,Lev,(frame_slot_sound(strlit "child") creation_finish_prefix eq_refl _ _ None Create Logic.I).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.

(* Rollback frame: an unchanged rollback (both snapshots cover) keeps all memory; a changed one needs bounded rows. *)
Definition rollback_ready {F}(s:state 64 F)(child:word 64):=
(snapshot_covers(memory s)child 168 264 /\snapshot_covers(memory s)child 176 272) \/
exists hp a b,child_access_rows s hp child a b /\w2n hp<=w2n child.
Lemma rollback_ready_fields {F}(s t:state 64 F)(child parent:word 64):
mapped s ->has_word s(strlit "child")child ->frame_record child ->frame_record parent ->w2n child<=w2n parent ->
rollback_ready s child ->evaluate(rollback_child_call,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Fc Fp Le[(A & B)|(hp & a & b & (Ac & St & A20 & S52 & AR & SR & Away & _) & Floor)] E.
- destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct(unchanged_child_rollback_call s t child k M Ch A B E W)as(_ & Mem & _).
intros i _;unfold gas_cell;apply Mem.
- exact(rollback_parent_fields s t child hp a b parent M Ch Floor Fc Fp Le Ac St A20 S52 AR SR Away E).
Qed.
Lemma rollback_ready_frame {F}(s t:state 64 F) child:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
rollback_ready s child ->rollback_ready t child.
Proof.
intros Mem Dom Byte[(A & B)|(hp & a & b & R & Floor)];[left;rewrite Mem;exact(conj A B)|right].
exists hp,a,b;exact(conj(rollback_rows_same_heap s t hp child a b Mem Dom Byte R) Floor).
Qed.

(* An empty-collection incorporate_child_on_success keeps all globals as well as the parent fields. *)



Import SourceSemantics.
Import Qz10ff Qz54 Qzf34.
(* The two message-dispatch callee frames, in the premise form of the _keys theorems. *)
Lemma dispatch_roll_frame {F}(fin:state 64 F)(ev parent:word 64):
mapped fin ->active_child fin ev ->frame_record ev ->frame_record parent ->w2n ev<=w2n parent ->rollback_ready fin ev ->
forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem _ _ Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ D))as Md.
assert(Ch:has_word ds(strlit "child")ev)by(unfold has_word;rewrite(dispatch_child fin ds D);exact Ev).
assert(Rd:rollback_ready ds ev).
{ apply(rollback_ready_frame fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ D))|exact Ready]. }
exact(rollback_ready_fields ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.



(* The state after the creation run is the entry of the rest of finish_child. *)
Definition creation_rest:=match drop_declarations 11(function_body guestFn_finish_child)with Seq _ r=>r|_=>panLang.Skip end.
Lemma no_reach_sz {F} X(s u:state 64 F) q:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=false ->~lreach X s q u.
Proof.
intros H R;pose proof(lreach_sub X s u q R)as I.
assert(T:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=true)by(apply existsb_exists;exists q;split;[exact I|apply N.eqb_refl]).
congruence.
Qed.
Lemma lchild_size {F} p(s:state 64 F) r w:lchild p s r w ->(exists g b,p=While g b) \/psize r<psize p.
Proof. intros L;destruct L;first[left;do 2 eexists;reflexivity|right;cbn[psize];try destruct(negb _);lia]. Qed.
Lemma lreach_self {F} p(s u:state 64 F):(forall g b,p<>While g b) ->lreach p s p u ->u=s.
Proof.
intros NW R;destruct(lreach_first _ _ _ _ R)as[(_ & ->)|(r & w & L & R')];[reflexivity|exfalso].
destruct(lchild_size _ _ _ _ L)as[(g & b & E)|Lt];[exact(NW g b E)|].
pose proof(lsub_size r p(lreach_sub r w u p R'));lia.
Qed.
Lemma creation_rest_reach {F}(e sn mid:state 64 F):
lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
lreach(function_body guestFn_finish_child)e creation_rest mid.
Proof.
intros R Run.
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.
exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run)).
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

(* Every lexical dispatch state comes from the actual creation_finish_prefix run (skipped or not). *)
Lemma dispatch_run {F}(e ds:state 64 F):lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
exists sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
memory ds=memory mid /\locals ds=locals mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(Qz1010.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "parent") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[now rewrite Mrec,Mev|split;[now rewrite Lrec,Lev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

(* The creation-arm callee frames at x=set_var empty v ds: the rollback from rollback_ready after the actual creation
   run, the success from empty collections at x; populated collections stay explicit. *)
Lemma creation_roll_frame {F}(fin:state 64 F)(rec ev parent:word 64):
mapped fin ->active_child fin ev ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell fin rec 0=panSem.Word parent ->
frame_record ev ->frame_record parent ->w2n ev<=w2n parent ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid ev) ->
forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent.
Proof.
intros M Ev Cur Word Fc Fp Le Ready ds v a D Run.
destruct(dispatch_run fin ds D)as(sn & mid & Lsn & Frame & Ch & Cr & Mem & Loc & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ D))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:has_word(set_var(strlit "empty")v ds)(strlit "child")ev).
{ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child fin ds D);exact Ev. }
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Frame;exact(proj1 M)).
assert(Rx:rollback_ready(set_var(strlit "empty")v ds)ev).
{ apply(rollback_ready_frame mid _ ev).
- exact Mem.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(state_frame sn)=ordinaryDomain);rewrite Frame;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(mapped_preserved _ _ _ _ Cr Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ D)),(evaluated_byte_order _ _ _ _ Cr).
change(be fin=be(state_frame sn));rewrite Frame;reflexivity.
- exact(Ready sn mid Lsn Frame Cr). }
exact(rollback_ready_fields _ a ev parent Mx Chx Fc Fp Le Rx Run).
Qed.
End Qz1ea2.

Module Qz1ea3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qz1d54 Qz6a1 Qz1ea2 Qzd4 Qz4a Qz54 Qz12a6 Qz2f2 Qz197 Qz332 Qz453.
Definition authorization_recipient_seed {F}(en:state 64 F):=exists msg key hp,
eval en authorization_msg=Some(ValWord msg) /\heap_ptr_at en hp /\w2n msg+176<=w2n hp /\
sourceBase<=w2n key /\w2n key+27<=w2n hp /\gas_cell en msg 32=Word key.

Lemma recipient_value_at {F}(s:state 64 F)msg key value:
has_word s(strlit "msg")msg ->gas_cell s msg 32=Word key ->eval s recipient_read=Some value ->value=ValWord key.
Proof.
intros M Cell E.
change(match eval s(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs s)(memory s)(structs s)|_=>None end=Some value)in E.
rewrite(increment_eval _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;try discriminate E.
change(memory s(msg+n2w 32)%w=Word key)in Cell;rewrite Cell in E;injection E as <-;reflexivity.
Qed.

Theorem initialized_recipient_key input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->authorization_recipient_seed en ->recipient_key_below en.
Proof.
intros D start Root(msg & key & hp & Read & Hp & Room & Low & High & Slot) u tab value R Named Actual.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(lr0 deleg_body en)as P.
rewrite written_prefix_shape in R.
change(lreach deleg_body en (Dec (strlit "msg") One authorization_msg
(Dec(strlit "te")One(authorization_read 8)(Dec(strlit "benv")One(authorization_read 0)
(DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)))) en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad & _)|(v & V & P1 & R1)];[discriminate Bad|rewrite Read in V;injection V as <-].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad & _)|(te & T & P2 & R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad & _)|(ben & Bn & P3 & R3)];[discriminate Bad|].
set(caller:=set_var(strlit "benv")ben(set_var(strlit "te")te(set_var(strlit "msg")(ValWord msg)en)))in *.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad & _)|(body & ls & rt & rv & fin & Enter & Run & _ & P4 & R4)];[discriminate Bad|].
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P3))as At.
destruct constructor_heap_checks as(W & I & F).
destruct(source_heap_region start caller constructor_binding (DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)
M(declaration_base _ _ _ D) W I eq_refl eq_refl F eq_refl At)as(h & Ptr & Base & Limit & Align).
change(heap_ptr_at en h)in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(authorization_table_entry caller body ls rt (proj1 Me)Enter)as(-> & KL & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock caller))fin hp 20 24 4 rv Me Hp Base Limit Align
ltac:(vm_compute;reflexivity) KL Cap Run)as(-> & stop & New).
set(gate:=set_var(strlit "written")(ValWord hp)(set_locals(locals caller)fin))in *.
assert(Cell:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
pose proof(constructor_heap_prefix (set_locals ls(dec_clock caller))fin hp _ Me Hp Limit Run _ Cell)as Kept.
assert(Written:has_word gate(strlit "written")hp)by apply cont_here.
rewrite written_first_site in P4,R4.
destruct(tseq _ _ _ _ _ _ _ P4 R4)as[(Bad & _)|[Inside|(z & Insert & P5 & R5)]].
- discriminate Bad.
- destruct(lreach_first _ _ _ _ Inside)as[(Bad & _)|(? & ? & L & _)];[discriminate Bad|inversion L].
- destruct(first_written_effect _ _ _ _ _ (path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P4)) Written New Insert)
as(_ & Loc & _ & _ & Old).
rewrite recipient_prefix_shape in P5,R5.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(Bad & _)|(rd & rl & rr & val & mid & Call & Zero & _ & P6 & R6)];[discriminate Bad|].
pose proof(lreach_self (Seq optional_recipient before_set_for) _ _ ltac:(intros;discriminate) R6)as ->.
destruct Call as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ (proj1 Me)P5)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (lreach_code _ _ _ _ (proj1 Me)P5) Zero)as Data.
set(cond:=set_var(strlit "vz")val(set_locals(locals z)mid))in *.
assert(Names:forall n,n<>strlit "vz" ->FLOOKUP(locals cond)n=FLOOKUP(locals gate)n).
{ intros n Ne;unfold cond;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
unfold has_word in Named;rewrite Names in Named by discriminate;rewrite Written in Named;injection Named as <-.
assert(Msg:has_word cond(strlit "msg")msg).
{ unfold has_word;rewrite Names by discriminate;unfold gate,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mem:gas_cell cond msg 32=gas_cell z msg 32)by exact(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Data)).
assert(GateCell:gas_cell gate msg 32=gas_cell en msg 32)by exact Kept.
assert(Final:gas_cell cond msg 32=Word key)by(exact(eq_trans Mem(eq_trans (Old _ (or_introl Cell))(eq_trans GateCell Slot)))).
exists key;exact(conj(recipient_value_at cond msg key value Msg Final Actual)(conj Low High)).
Qed.

Import Qz1d30 Qzf0d.
End Qz1ea3.

Module Qz1ea4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d63 Qz1d62 Qz1d58 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz150a Qzfcf SiteEm Qz1010 Qz1218 Qz81 Qz31e Qze1 Qz1e Qz18 Qz3 Qz5 Qz2ac Qz1270 Qz101e.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d64 Qz1d67 Qz1541 Qz1543 Qz31f Qz318 Qz173 Qz105f Qze3.
Definition delete_call (p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "jdel")
|_=>false end.
Example delegated_destroy_check:
forallb(fun p=>negb(delete_call p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(delete_call p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_destroy_site {F} mark(en s:state 64 F) site:
forallb(fun p=>negb(mark p))(subs deleg_body)=true ->
forallb(fun g=>bool_decide(g=strlit "destroy_storage") || forallb(fun p=>negb(mark p))(subs(bodyof g)))sender_callees=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->
exists u,reached deleg_body en (function_body guestFn_destroy_storage)u /\ lreach(function_body guestFn_destroy_storage)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.

Theorem delegated_destroy_caller {F}(en s:state 64 F) site:
code en=guest_table ->reached deleg_body en site s ->delete_call site=true ->
exists u,reached deleg_body en (function_body guestFn_destroy_storage)u /\ lreach(function_body guestFn_destroy_storage)u site s.
Proof. exact(delegated_destroy_site delete_call en s site (proj1 delegated_destroy_check)(proj2 delegated_destroy_check)). Qed.

Theorem delegated_destroy_origin {F}(en z:state 64 F):
code en=guest_table ->reached deleg_body en(journal_root true)z ->
exists writer,reached deleg_body en(function_body guestFn_destroy_storage)writer /\
reached(function_body guestFn_destroy_storage)writer(journal_root true)z.
Proof.
intros C At;destruct journal_origin_checks as(Names & Parents & _).
destruct(reached_incoming journal_function_start(fun _=>false)Qz1541.journal_name Names Parents
deleg_body en z (journal_root true) C eq_refl eq_refl At eq_refl)
as(p & s & Prior & _ & [Bad|(f & xs & ls & rt & N & Here & Enter & ->)]);[discriminate Bad|].
assert(Name:f=strlit "jdel").
{ unfold Qz1541.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[|reflexivity].
pose proof Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Prior)(jname_declaration false)Look)as Bad;discriminate Bad. }
subst f;assert(D:delete_call p=true)by(destruct p;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(delegated_destroy_caller en s p C Prior D)as(w & W & L).
exists w;split;[exact W|exact(enter_observed_call _ w p s _ xs _ ls rt(lreach_reached _ _ _ _ L)Here Enter)].
Qed.
End Qz1ea4.

Module Qz1ea5.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz3 Qzeff Qz1 Qz378 Qz18 Qz67 Qz2ac Qz81 Qze9a Qze99 Qze97 Qz5 Qzc08 Qz1e Qz159 Qzc06 Qz4f.

Open Scope N_scope.
Local Opaque evaluate.

Theorem returning_delete_cell_above_heap {F}(s t:state 64 F)hp row ret a:
reusable_instance_ready s hp row ->w2n hp<=w2n heap_limit ->code s=guest_table ->
has_word s(strlit "t")(table_address row) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Hi Code Tab Run Above.
apply(runtime_delete_writes s t row hp ret Ready Code Tab Run a).
destruct Ready as(Base & Width & Stride & Arrays).
intros(b & n & Segment & Cell & CellEnd).
destruct(reusable_table_contents_segments s hp _ _ _ _ Arrays Base Stride b n Segment)
as(_ & _ & End).
change scratchStart with (w2n heap_limit) in Above;lia.
Qed.
End Qz1ea5.

Module Qz1ea6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzd4 Qz3 Qz16e2 Qz16e8 Qz1 Qzd52 Qz18 Qz2ac Qz54 Qz81 Qzeff Qz16de Qze97 Qz1ea5 Qz129c Qz5 Qzc08 Qz6a5 Qz8c5 Qz4f.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation table_del := (function_body guestFn_htab_del).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem returning_clear_storage_mark_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run High.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exact(reusable_set_high s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run a High).
Qed.

Theorem returning_clear_storage_delete_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run High.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep)].
- exact(f_equal(fun data=>fst data a)Early).
- assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(returning_delete_cell_above_heap inside last hp row v a Ready Hi
(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Keep a High).
Qed.
End Qz1ea6.

Module Qz1ea7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz16e2 Qz16e8 Qz1 Qzd52 Qz18 Qz2ac Qz54 Qz81 Qze9a Qzefe Qz16de Qze97 Qze9b Qz129c Qz670 Qzc08 Qz6a5 Qz159 Qz8c5.

Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma message_word_in_interval(msg fence first a:word 64):
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
contained_word msg 176 a ->contained_word fence (w2n first-w2n fence)a.
Proof. unfold contained_word;lia. Qed.

Theorem returning_clear_storage_mark_keeps_message_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Low:88<=w2n fence)
by(exact(proj1(Bounds _ _ Own))).
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run fence(w2n first-w2n fence)a
Low ltac:(lia)ltac:(lia)((proj1(apart_as_segments _ _))Apart _ _ Own)
(message_word_in_interval msg fence first a Fence Msg Cell)).
Qed.

Theorem returning_clear_storage_delete_keeps_message_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Disjoint:apart_from(fun b len=>b=fence /\len=w2n first-w2n fence)row).
{ intros b len b' len' [-> ->] Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(runtime_delete_writes inside last row next v Ready (proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(apart_cell row fence (w2n first-w2n fence)a Disjoint(message_word_in_interval msg fence first a Fence Msg Cell))).
unfold contained_word in Cell;apply Writes;[left;lia|lia].
Qed.
End Qz1ea7.

Module Qz1ea8.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qz4a Qz184 Qz18 Qzdf2 Qz129a Qz54 Qzefe Qze99 Qze97 Qz152e Qz670 Qzc08 Qz6a5 Qzf83 Qz159 Qzc06 Qzebc Qz4f.

Open Scope N_scope.

Theorem runtime_key_set_keeps_read_indexes {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address selected) ->
truncate_row s hp selected ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp selected key ->
read_indexes s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from owns row ->apart_from(instance_segments row)selected) ->
mapped s ->has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)
as(stop & target & Next & Span & Addr & Width & Done & Tables & Keep).
split;[exact Tables|].
pose proof R as(h & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next (proj1 Span) Domain Byte _ _ _).
- unfold gas_cell;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents B Wide b len Seg)
as(Low & Len & Top).
exact(reusable_set_segment s t hp selected key value ret (proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top
((proj1(apart_as_segments _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.

Theorem runtime_set_keeps_read_indexes {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address selected) ->
truncate_row s hp selected ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address selected)(array_order(table_arrays_at selected))
(array_capacity(table_arrays_at selected))key hp(table_bytes selected) ->
read_indexes s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from owns row ->apart_from(instance_segments row)selected) ->
mapped s ->has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
exact(runtime_key_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit (or_introl Key)Indexes Apart Map Tab K V Run).
Qed.
End Qz1ea8.

Module Qz1ea9.
Import Base.
Import words.
Import finite_map.
Import list.
Import panSem pan_commonProps.
Import Qzd65 Qz6aa Qzd4 Qz184 Qzc0c Qzed2 Qze97 Qzc08 Qz6a5 Qz159 Qz8c5 Qzebc.

Open Scope N_scope.

Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:
List.Forall2 P xs ys ->List.In x xs ->
exists i y,List.nth_error xs i=Some x /\List.nth_error ys i=Some y /\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros [<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i & y & Left & Right & Good);exists(S i),y;auto.
Qed.

Theorem runtime_transaction_read_apart {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec changed:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address changed) ->reusable_instance_ready s hp changed ->
forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from(instance_segments row)changed.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Heap Member Different Field Ready base off row Read Slot Live.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
set(members:=(old++fresh)++warm)in *.
assert(Chosen:forall base spec row,represents_block_row s base spec row ->List.In row members ->
forall expected,reusable_instance_ready s hp expected ->
gas_cell s base(record_offset spec)=Word(table_address expected) ->row=expected).
{ intros base0 spec0 item Bind In Expected Rdy Cell.
destruct Bind as((_ & Value) & _ & _).
apply(reusable_address_unique s hp hp item Expected (proj1(proj1 Group item In))Rdy).
congruence. }
destruct(row_at_index _ _ _ _ Tx Member)as(i & selected & AtSpec & AtSel & Binding).
assert(InSel:List.In selected members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtSel. }
pose proof(Chosen tx spec selected Binding InSel changed Ready Field)as ->.
assert(TxAddr:List.In(table_address changed)(map table_address fresh)).
{ apply in_map;eapply List.nth_error_In;exact AtSel. }
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique as Outer.
assert(TxND:List.NoDup(map table_address fresh))by(now apply NoDup_app_remove_l in Outer).
pose proof(NoDup_app_disj (map table_address old) (map table_address fresh) Outer)as Between.
destruct Read as[(-> & ->)|(-> & ->)].
- assert(MemberBlock:List.In account_index_table (block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_at_index _ _ _ account_index_table Block MemberBlock)
as(j & peer & _ & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen bs account_index_table peer Bind InPeer row (proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
apply(Between (table_address row));[apply in_map;eapply List.nth_error_In;exact AtPeer|now rewrite <-Eq].
- destruct(row_at_index _ _ _ (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))
as(j & peer & AtRead & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen tx (Build_record_table 8 20 24 32) peer Bind InPeer row
(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
assert(AtAddress:List.nth_error(map table_address fresh)i=Some(table_address changed)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtReadAddress:List.nth_error(map table_address fresh)j=Some(table_address row)).
{ rewrite List.nth_error_map,AtPeer;reflexivity. }
assert(InRange:(i<length(map table_address fresh))%nat).
{ apply List.nth_error_Some;rewrite AtAddress;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)TxND i j InRange);congruence).
subst j;rewrite AtSpec in AtRead;injection AtRead as ->;apply Different;reflexivity.
Qed.
End Qz1ea9.

Module Qz1eaa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzdef Qzd4 Qz3 Qz16e8 Qz1 Qz16a Qz4a Qz184 Qz18 Qzdf7 Qzdf2 Qz2ac Qz129a Qz81 Qze97 Qz1ea8 Qz127d Qz129c Qz1ea9 Qz5 Qz670 Qzc08 Qz8f2 Qz6ac Qz6a5 Qzf83 Qz159 Qzc06 Qz8c5 Qzebc Qz4f.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem returning_indexed_clear_storage_mark {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->reached clear_storage en table_set s ->
(forall hp row key,heap_ptr_at s hp ->gas_cell s tx 24=Word(table_address row) ->
reusable_instance_ready s hp row ->has_word s(strlit "key")key ->truncate_row s hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)) ->
evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R Map Tables Reads Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
assert(Member:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables Member Field)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field Ready K)as(Row & Query).
refine(runtime_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_mark_row row hp key(n2w 1)ret Tables Member Field Row Ptr Align Hi Query Reads _
(path_mapped _ _ _ _ Map Visit)T K V Run).
intros base off peer Which Slot Live _.
exact(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row
Tables Ptr Member ltac:(discriminate)Field Ready base off peer Which Slot Live).
Qed.

Theorem returning_indexed_storage_key {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
code s=guest_table ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->R s ->read_indexes s bs tx ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R Code Key (Before & After) Tables Reads Run.
set(buf:=block_key_address bs)in *.
destruct(storage_key_range s t buf ret Code Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split.
- exact(runtime_storage_key_frame s t bs pl rows n bo arr tx log builder msg fence first
Tables Before After Names Domain Byte Words).
- pose proof Tables as(hp & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr Stop (N.le_refl _) Domain Byte _ _ _).
+ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold gas_cell;apply Words;left;rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first buf 64)
by(left;apply active_key_region).
specialize(Away buf 64 b len Buffer Seg);unfold segment_apart in Away;unfold contained_word in Cell.
apply Words;lia.
Qed.
End Qz1eaa.

Module Qz1eab.
Import Base Classical.
Import words.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz318 Qz31f Qze78 Qze1 Qz31e Qz81 Qz327 Qz5 Qz1530 Qz173 Qz1e69.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Local Definition storage_mark(p:prog 64):bool:=
match p with Call(Some(None,None))f
[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&
bool_decide(k=strlit "k") &&bool_decide(v=n2w 1)
| _=>false end.

Local Definition mark_parent(p:prog 64):bool:=
match p with
| Seq a b=>storage_mark a &&negb(storage_mark b)
| DecCall k One f _ b=>storage_mark b&&bool_decide(k=strlit "k")&&bool_decide(f=strlit "sk_make")
| _=>false end.

Local Definition out_of_scope_parent(p:prog 64):bool:=
match p with Seq a _=>storage_mark a|_=>false end.
Local Definition nested_callees:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))nested_callees.
Local Definition unexpected_set(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")&&negb(storage_mark p)
| _=>false end.

Local Example storage_mark_checked:
origins_checked storage_mark mark_parent no_origin /\
excludes_site(disallowed_parent storage_mark mark_parent)(fun _=>true)clear_storage=true /\
forallb(excluded_entry unexpected_set in_clear)(functions guestAst)=true /\
excludes_site unexpected_set in_clear clear_storage=true /\
forallb(excluded_entry out_of_scope_parent in_clear)(functions guestAst)=true /\
excludes_site out_of_scope_parent in_clear clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example storage_key_decl:
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [in_clear].

Local Lemma reached_storage_mark {F}(en caller:state 64 F)site args:
code en=guest_table ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->storage_mark site=true.
Proof.
intros Code At Call.
destruct storage_mark_checked as(_ & _ & Sites & Safe & _).
pose proof(excluded_reach _ _ Sites _ _ _ _ Code Safe At)as Good.
destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
cbn[unexpected_set]in Good;apply Bool.negb_false_iff;exact Good.
Qed.

Theorem clear_storage_mark_uses_key_buffer {F}(en caller:state 64 F)site args buf:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->has_word caller(strlit "k")buf.
Proof.
intros Code Buf Fit At Call.
destruct storage_mark_checked as((Decl & Parents) & Root & _ & _ & Local & Scope).
pose proof(reached_storage_mark en caller site args Code At Call)as Mark.
destruct(reached_incoming storage_mark mark_parent no_origin Decl Parents clear_storage en caller site
Code Root eq_refl At Mark)as(p & s & Visit & Edge & [Parent|(f & xs & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(excluded_reach _ _ Local _ _ _ _ Code Scope Visit)as Only.
pose proof(path_code _ _ Code _ _ Visit)as Cs.
destruct p;try discriminate Parent.
- change(storage_mark p1=false)in Only.
change(storage_mark p1 &&negb(storage_mark p2)=true)in Parent.
rewrite Only in Parent;discriminate Parent.
- destruct s0;try discriminate Parent.
cbn[mark_parent]in Parent;apply andb_true_iff in Parent as[Both Name];apply andb_true_iff in Both as[_ Slot].
apply bool_decide_spec in Name,Slot;subst.
inversion Edge;subst.
+ match goal with Entry:Qz81.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
discriminate Mark.
+ match goal with Entry:Qz81.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
assert(ReachedKey:reached clear_storage en storage_key(set_locals ls(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Visit _);eapply bound_run;eassumption. }
assert(Global:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "sk_buf")=Some(ValWord buf)).
{ rewrite(transfer_table_bindings_at_reached en _ _ _ (or_intror(or_introl eq_refl))Code ReachedKey);
[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]. }
match goal with KeyRun:evaluate(storage_key,set_locals ls(dec_clock s))=(Some(panSem.Return ?ret),_)|-_ =>
pose proof(returning_storage_key_is_buffer (set_locals ls(dec_clock s)) _ buf ret Cs Global Fit KeyRun)as ->
end.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Local Lemma storage_mark_key_operand p args:
storage_mark p=true ->calls_here p(strlit "htab_set")args ->
exists field value,args=[field;Var Local(strlit "k");value].
Proof.
intros Mark Call;unfold storage_mark in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[calls_here]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix _];apply andb_true_iff in Prefix as[_ Key].
apply bool_decide_spec in Key;subst;eauto.
Qed.

Local Example storage_mark_decl:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem clear_storage_mark_entry_key {F}(en caller:state 64 F)site args buf ls rt:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->
Qz81.entry_call caller(strlit "htab_set")args(function_body guestFn_htab_set)ls rt ->
has_word (set_locals ls(dec_clock caller))(strlit "key")buf.
Proof.
intros Code Buf Fit At Call Enter.
pose proof(clear_storage_mark_uses_key_buffer en caller site args buf Code Buf Fit At Call)as Key.
destruct(storage_mark_key_operand site args (reached_storage_mark en caller site args Code At Call)Call)
as(field & value & ->).
destruct Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(eval caller field)as[tab|]in Args;[|discriminate Args].
destruct(eval caller value)as[val|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ At),storage_mark_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz1eab.

Module Qz1eac.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qzef0 Qz3 Qz1 Qz4a Qz184 Qz18 Qzdf2 Qzefe Qze99 Qze97 Qz152e Qz178a Qz5 Qz670 Qzc08 Qz6a5 Qzf83 Qz159 Qzc06 Qz129d Qz8c5 Qzeed Qzebc Qz4f.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_transaction_key_set_keeps_fields_and_regions {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer) /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(stop & target & Stop & Span & Address & Size & New & Tables & Keep).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(widen_truncate_row t hp stop other (proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(truncate_row_segments s t hp other Row Domain Byte).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment s t hp r key value ret (proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell).
Qed.

Theorem returning_transaction_key_set_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(returning_transaction_key_set_keeps_fields_and_regions s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(Tables & Cells & Links & Regions).
exact(conj Tables(conj Cells Links)).
Qed.

Theorem returning_transaction_set_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))
key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
exact(returning_transaction_key_set_keeps_linked_fields s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit (or_introl Key)Map T K V Run).
Qed.
End Qz1eac.

Module Qz1ead.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz4f5 Qzd4 Qz3 Qzd65 Qzdef Qz1ea6 Qz1ea7 Qz1eaa Qz16e8 Qz1 Qz318 Qz16a Qz4a Qz12a4 Qz18 Qzdf7 Qzdf2 Qze78 Qze89 Qzc0c Qz129e Qz2ac Qz123e Qz12a3 Qz129a Qz55 Qzed2 Qze1 Qz31e Qze38 Qz81 Qz479 Qz1eab Qze97 Qz129c Qz1eac Qz5 Qz670 Qzc08 Qz8f2 Qz6ac Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qz173 Qz129d Qz8c5 Qz1e69 Qzebc Qz4f.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem indexed_storage_clear_reached_call_with_message {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\
(forall a,contained_word msg 176 a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(returning_indexed_clear_storage_mark en z t bs pl rows n bo arr tx log builder msg fence first
ret Map Tables Indexes Entered Supported Run)as(Next & ReadNext).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(returning_transaction_set_keeps_linked_fields z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query
(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & RecordCell & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
* split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(returning_clear_storage_mark_keeps_high_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(returning_clear_storage_mark_keeps_message_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run Cell).
exact(Message a Cell).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(old_owned_region_keeps_transaction_fields z t bs pl rows n bo arr tx log builder msg fence first
hp hp (block_key_address bs)64 Tables Ptr Stop (N.le_refl _)Buffer (proj2 Order)Domain Byte Writes)as(Keep & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
* split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(Message a Cell)|right].
unfold contained_word in Cell;pose proof(proj2 Order);lia.
Qed.

Theorem indexed_storage_clear_reached_call {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
destruct(indexed_storage_clear_reached_call_with_message en caller site f args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked At Call Marker)
as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Links(conj Cells Scratch))))).
Qed.
End Qz1ead.

Module Qz1eae.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd65 Qz8b7 Qzd4 Qz4a Qzd52 Qzdcd Qzd5d Qz129a Qz1382 Qze99 Qze97 Qz670 Qzc08 Qz159 Qz4f.

Open Scope N_scope.

Theorem runtime_journal_keeps_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros Tables Read Ptr Stop Al Span Before After BG TG Domain Byte Write.
split.
- exact(runtime_tables_across_journal s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After BG TG Domain Byte Write).
- pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Read Ptr Stop (proj1 Span) Domain Byte _ _ _).
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(J:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents B Wide b len Seg)
as(_ & _ & Top).
specialize(Away log journal_bytes b len J Seg).
unfold contained_word in Cell;unfold segment_apart in Away;apply Write;lia.
Qed.
End Qz1eae.

Module Qz1eaf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1e66 Qz1 Qz4a Qzd52 Qzdcd Qz184 Qz18 Qzdf2 Qz129e Qz2ac Qzd5d Qz129a Qzf19 Qz54 Qz55 Qzed2 Qz81 Qzdd3 Qz1eae Qze97 Qz1ea8 Qz152e Qz129c Qz1ea9 Qz1eac Qzc08 Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qz129d Qz8c5 Qzebc Qz4f.

Import Qz670.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_indexed_commit_jset_keeps_fields_and_message {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:table_bytes row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(table_address row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot z base off(table_address q) ->truncate_row z stop q ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)q ->
apart_from(instance_segments q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(runtime_transaction_read_apart z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(runtime_key_set_keeps_read_indexes z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(returning_transaction_key_set_keeps_fields_and_regions z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(runtime_msg_state_frame last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(read_indexes_state_frame last t bs tx End ReadsLast)|split;[|split]].
- apply(transaction_field_floor_frame s t tx Floor);intros spec MemberSpec.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell s tx(record_offset spec)).
rewrite End;change(gas_cell last tx(record_offset spec)=gas_cell s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(linked_transaction_field_data last t tx spec(f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros a Cell.
assert(OwnMsg:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Within:contained_word fence(w2n first-w2n fence)a)by(unfold contained_word in *;lia).
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold contained_word in Cell;apply Write;[left;lia|lia].
Qed.
End Qz1eaf.

Module Qz1eb0.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qz4a Qz378 Qzeb3 Qz18 Qzdf2 Qzc0c Qz129a Qzed2 Qze9a Qze96 Qze9f Qze97 Qz1ea9 Qz670 Qzc08 Qz6a5 Qz159 Qzc06 Qz8c5 Qzebc.

Open Scope N_scope.

Theorem runtime_transaction_delete_keeps_reads {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first spec hp selected ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
R s ->read_indexes s bs tx ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address selected) ->truncate_row s hp selected ->heap_ptr_at s hp ->
mapped s ->has_word s(strlit "t")(table_address selected) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R owns Tables Reads Member Different Field Row Ptr Map Tab Run.
pose proof(proj1 Map)as Code.
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,heap_ptr_at s frontier ->
represents_block_row s tx spec row ->reusable_instance_ready s frontier row ->
reusable_table_contents t frontier(table_address row)(table_bytes row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=selected)
by(apply(reusable_address_unique s hp hp row selected Ready (proj1 Row));congruence).
subst row;exact(proj1(linked_member_delete s t hp selected ret (proj1 Row)(proj2 Row)Code Tab Run)). }
destruct(runtime_message_delete s t bs pl rows n bo arr tx log builder msg fence first transaction_fields
spec (table_address selected)ret Tables Member Field Map Tab Run Contents)as(TablesT & Keep & High).
split;[exact TablesT|].
pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(PtrT:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr PtrT (N.le_refl _) Domain Byte _ _ _).
- unfold gas_cell;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Live _ b len cell Seg Cell.
pose proof(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec selected Tables Ptr Member Different Field (proj1 Row)base off q Which Slot Live)as ApartRows.
apply(runtime_delete_writes s t selected hp ret (proj1 Row)Code Tab Run).
intros(addr & size & Target & CellIn).
pose proof(ApartRows b len addr size Seg Target)as Disjoint.
unfold segment_apart in Disjoint;unfold contained_word in *;lia.
Qed.
End Qz1eb0.

Module Qz1eb1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qz4a Qz184 Qzeb3 Qz18 Qzdf2 Qzc0c Qzed2 Qze96 Qze9a Qze9f Qze97 Qz178a Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz129d Qz8c5 Qzeed Qzebc Qz4f.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_transaction_delete_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->
mapped s ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Map T Run.
pose proof(proj1 Map)as Code.
destruct(linked_member_delete s t hp r ret (proj1 Linked)(proj2 Linked)Code T Run)as(Deleted & Links).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,heap_ptr_at s frontier ->
represents_block_row s tx spec row ->reusable_instance_ready s frontier row ->
reusable_table_contents t frontier(table_address row)(table_bytes row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=r)by(apply(reusable_address_unique s hp hp row r Ready (proj1 Linked));congruence).
now subst row. }
destruct(runtime_message_delete s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(table_address r)ret Layout Member Slot Map T Run Contents)as(Tables & Keep & High).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Stop:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists hp,r;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(proj1 Linked)as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Deleted)))Links).
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists hp,other;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(truncate_row_segments s t hp other Row Domain Byte).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
intros b len a Seg Cell;apply(runtime_delete_writes s t r hp ret (proj1 Linked)Code T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold segment_apart in Disjoint;unfold contained_word in *;lia.
Qed.
End Qz1eb1.

Module Qz1eb2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz16e2 Qz1 Qzd52 Qzdcd Qz18 Qz129e Qz2ac Qzd5d Qz12a3 Qz129a Qz54 Qz55 Qzed2 Qz81 Qz1eb0 Qz16de Qz1eae Qze97 Qz1eb1 Qz129c Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc Qz4f.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_indexed_storage_delete_keeps_fields {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Reads & Ordered & Link);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Reads(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Link spec Member)). }
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t Early Domain Byte(conj Layout(conj Indexes(conj Floor Links)))).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
destruct(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Indexes Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)as(_ & ReadsZ).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Ordered:transaction_fields_after_record z tx).
{ apply(transaction_field_floor_frame s z tx Floor);intros spec Member;exact(Old _ (transaction_field_fits spec Member)). }
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:truncate_row z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 32=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
destruct(runtime_transaction_delete_keeps_reads z last bs pl rows n bo arr tx log builder msg fence first
storage_outer_row stop row value Tables ReadsZ Member ltac:(discriminate)Slot
Selected Stop M T Eval)as(TablesLast & ReadsLast).
destruct(returning_transaction_delete_keeps_linked_fields z last bs pl rows n bo arr tx log builder msg fence first
stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval)as(_ & CellsLast & LinkedLast).
apply(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)).
split;[exact TablesLast|split;[exact ReadsLast|split]].
+ apply(transaction_field_floor_frame z last tx Ordered);intros spec MemberSpec;exact(CellsLast _ (transaction_field_fits spec MemberSpec)).
+ intros spec MemberSpec;exact(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec)))).
Qed.
End Qz1eb2.

Module Qz1eb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz4f5 Qz1c6 Qz2e9 Qzd7f Qz3 Qzfc Qze0 Qz54 Qz55 Qze1 Qz81 Qz679 Qz5 Qz890 Qz8f.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Definition storage_clear_delete_args:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Definition storage_clear_delete_call:=Call(Some(None,None))(strlit "jdel")storage_clear_delete_args.
Local Definition return_zero:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition delete_tail:=Seq storage_clear_delete_call return_zero.
Local Definition after_lookup:=
match clear_storage with Dec _ _ _ (DecCall _ _ _ _ body)=>body|_=>Skip end.
Local Definition early_test:=match after_lookup with Seq p _=>p|_=>Skip end.
Local Definition on_hit:=match after_lookup with Seq _ q=>q|_=>Skip end.
Local Definition lookup_mark(p:prog 64):=
match p with Seq(If _ (panLang.Return _) Skip)(Dec _ _ _ _)=>true|_=>false end.
Local Definition delete_tail_mark(p:prog 64):=
match p with Seq(Call _ f _)(panLang.Return _) => bool_decide(f=strlit "jdel")|_=>false end.

Local Example clear_prefix_checked:
prefix_target lookup_mark [] clear_storage=Some after_lookup /\
prefix_target delete_tail_mark [] on_hit=Some delete_tail /\
arithmetic_read_only(arithmetic_reader 10)(before_mark lookup_mark clear_storage)=true /\
arithmetic_read_only(arithmetic_reader 10)early_test=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example after_lookup_shape:after_lookup=Seq early_test on_hit.
Proof. reflexivity. Qed.

Local Example journal_delete_decl:
FLOOKUP guest_table(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem returning_storage_clear_cut {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/
exists caller en last value,reached clear_storage s storage_clear_delete_call caller /\
reached clear_storage s journal_del en /\state_frame en=state_frame caller /\
evaluate(journal_del,en)=(Some(panSem.Return value),last) /\state_frame t=state_frame last.
Proof.
intros Code Run.
destruct clear_prefix_checked as(Lookup & Delete & Pure & Guard).
destruct(checked_prefix_path _ _ _ _ Lookup _ _ _ _ _ (reached_root _ _)Run)
as(u & result & Path & At & _ & Suffix).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(v & Full & Frame).
rewrite Run in Full;injection Full as <-.
rewrite after_lookup_shape in At,Suffix.
rewrite evaluate_eqn in Suffix;cbn[evaluate_body]in Suffix;rewrite fix_clock_evaluate in Suffix.
destruct(evaluate(early_test,u))as[[out|] z]eqn:Gate.
- left;assert(Out:out=panSem.Return ret)by(congruence);assert(EndState:z=result)by(congruence).
subst out z.
destruct(before_mark_state _ _ _ _ _ Path)as(mid & Prefix & Entry).
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10)
_ Pure s mid None Code Prefix)as Begin.
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10)
_ Guard u result (Some(panSem.Return ret))
(path_code _ _ Code _ _ At)Gate)as End.
change(memory_globals (state_frame t)=memory_globals s).
rewrite Frame;change(memory_globals result=memory_globals s).
now rewrite End,<-Entry,Begin.
- pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Hit.
destruct(checked_prefix_path _ _ _ _ Delete _ _ _ _ _ Hit Suffix)
as(caller & stop & Cut & Tail & _ & Exec).
destruct(caller_path_exit_frame _ _ _ _ _ Cut _ _ Exec)as(w & Whole & Same).
rewrite Suffix in Whole;injection Whole as <-.
destruct(returning_sequence storage_clear_delete_call return_zero caller stop ret eq_refl Exec)
as(after & Call & Return).
unfold return_zero in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return.
injection Return as <- <-.
pose proof(reached_child _ _ _ _ _ _ Tail (seq_left_run _ _ _))as Seen.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)
as(vs & body & ls & rt & value & last & Args & Look & Body & _ & ->).
assert(Entered:entry_call caller(strlit "jdel")storage_clear_delete_args body ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Call]]. }
pose proof(path_code _ _ Code _ _ Seen)as C.
unfold lookup_code in Look;rewrite C,journal_delete_decl in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
right;exists caller,(set_locals ls(dec_clock caller)),last,value.
split;[exact Seen|split;[|split;[reflexivity|split;[exact Body|]]]].
+ exact(reached_child _ _ _ _ _ _ Seen(called_run _ _ _ _ _ _ _ Entered)).
+ now rewrite Frame,Same.
Qed.
End Qz1eb3.

Module Qz1eb4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd4 Qz3 Qz1eb2 Qz1ea6 Qz1ea7 Qz1ead Qzd52 Qz18 Qzdf7 Qz12a3 Qz129a Qz54 Qz55 Qze97 Qz5 Qz670 Qz8f2 Qz1eb3 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Theorem returning_indexed_storage_clear_with_message {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live & Indexes & Ordered & Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked
(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)
(returning_indexed_storage_delete_keeps_fields en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))
as(Live & IndexesLast & OrderedLast & LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+ intros a High;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_high_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Scratch a High).
+ intros a Cell;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_message_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Message a Cell).
Qed.

Theorem returning_indexed_storage_clear {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
destruct(returning_indexed_storage_clear_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End Qz1eb4.

Module Qz1eb5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz4f5 Qzd4 Qz3 Qz1e6a Qz1eaf Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz129a Qz54 Qz55 Qze1 Qz81 Qz64f Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz8f2 Qz6ac Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qz129d Qz8c5 Qz1e69.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP guest_table f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.

Import Qz670.

Theorem returning_indexed_commit_frame {F}(en t:state 64 F)ret(P:state 64 F->Prop):
code en=guest_table ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v) ->
returning_frame_calls commit en P commit_writer ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->P en ->P t.
Proof.
intros Code Same Writers Run Seed.
assert(Callees:forall fuel,returning_frame_calls commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(path_code _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
exact(Same (state_frame u)(state_frame v)
(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B Inv)].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Same (state_frame t)t eq_refl eq_refl eq_refl).
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I (Same en (state_frame en)eq_refl eq_refl eq_refl Seed)).
Qed.

Theorem returning_indexed_modify_state_commit_with_message {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,contained_word msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Scratch & Message);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Scratch & Message).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High.
rewrite(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(returning_indexed_commit_frame en t ret P Code Same Writers Run (conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))).
Qed.

Theorem returning_indexed_modify_state_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
destruct(returning_indexed_modify_state_commit_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End Qz1eb5.

Module Qz1eb6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzd4 Qz3 Qz1e67 Qz1 Qzd52 Qz18 Qzdf7 Qz129a Qz1eb5 Qze97 Qz5 Qzc08 Qz8f2 Qz6ac Qzf83 Qz129f Qz129d Qz8c5 Qz4f.

Open Scope N_scope.

Definition separated_account_commit_key tx (key:word 64):=
w2n key+27<=w2n(tx:word 64)+72 \/(w2n heap_limit<=w2n key /\w2n key+20<=dimword 64).

Theorem returning_indexed_commit_with_separated_key {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")address ->separated_account_commit_key tx address ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(returning_indexed_modify_state_commit en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en from address (proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold has_word in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End Qz1eb6.

Module Qz1eb7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz8c9 Qz109e Qz3 Qz12a0 Qz18 Qz129a Qze97 Qz5 Qz159 Qzddd Qz129f Qz129d Qz8c5 Qz4f.

Open Scope N_scope.

Local Abbreviation copy_body := (function_body guestFn_acct_copy).

Theorem returning_account_copy_heap_frame {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
table_heap_frame s t hp (heap_next hp(n2w 56)).
Proof.
intros Map Ptr Al Hi Run.
destruct(acct_copy_fresh s t hp ret Map Ptr Hi Run)as(_ & Span & G & Keep).
set(next:=heap_next hp(n2w 56))in *.
assert(Aligned:aligned 3 next).
{ apply aligned_iff in Al;apply aligned_iff.
change(w2n hp mod 8=0)in Al.
unfold next;change 56 with(8*7);rewrite aligned_heap_next_words by
(try exact Al;change(w2n heap_limit)with 2952790016 in Hi;
change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
constructor.
- exact Ptr.
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Aligned.
- lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Domain.
- exact Byte.
- exact Keep.
Qed.

Theorem returning_account_copy_keeps_indexed_tables {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Run.
pose proof Layout as(hp & old & fresh & warm & Ptr & Align & Hi & _).
exact(indexed_table_heap_frame s t bs pl rows n bo arr tx log builder msg fence first
hp (heap_next hp(n2w 56)) Layout Indexes Floor Links (returning_account_copy_heap_frame s t hp ret Map Ptr Align Hi Run)).
Qed.
End Qz1eb7.

Module Qz1eb8.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz922 Qz318 Qz31f Qze78 Qze1 Qz31e Qz81 Qz327 Qz5 Qz61b.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation commit_name := (strlit "modify_state_commit").

Local Definition commit_body_marker (p:prog 64):bool:=
match p with Seq a (DecCall _ _ f _ (Seq (If _ _ _) (panLang.Return _))) =>
invokes_name (strlit "set_account") a && bool_decide(f=strlit "acct_is_empty")
| _=>false end.

Local Definition transfer_commit key account (p:prog 64):bool:=
match p with panLang.Call (Some(None,None)) f [Var Local k;Var Local v] =>
bool_decide(f=commit_name) && bool_decide(k=key) && bool_decide(v=account)
| _=>false end.

Local Definition sender_commit:=transfer_commit(strlit "sender")(strlit "s").
Local Definition recipient_commit:=transfer_commit(strlit "recipient")(strlit "r").
Local Definition transfer_names:=Eval vm_compute in call_closure 5000 [](Qze78.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition other_commit p:=invokes_name commit_name p &&negb(sender_commit p ||recipient_commit p).
Local Definition commit_parent mark (p:prog 64):bool:=
match p with Seq a b=>mark a &&negb(mark b)|_=>false end.

Local Example commit_origins_checked:
origins_checked commit_body_marker no_origin (fun f=>bool_decide(f=commit_name)) /\
excludes_site(disallowed_parent commit_body_marker no_origin)(fun _=>true)move=true /\
forallb(excluded_entry other_commit transfer_callee)(functions guestAst)=true /\
excludes_site other_commit transfer_callee move=true /\
origins_checked sender_commit (commit_parent sender_commit) no_origin /\
excludes_site(disallowed_parent sender_commit (commit_parent sender_commit))(fun _=>true)move=true /\
forallb(excluded_entry (commit_parent sender_commit) transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "sender")(commit_parent sender_commit)transfer_callee move=true /\
origins_checked recipient_commit (commit_parent recipient_commit) no_origin /\
excludes_site(disallowed_parent recipient_commit (commit_parent recipient_commit))(fun _=>true)move=true /\
forallb(excluded_entry (commit_parent recipient_commit) transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "recipient")(commit_parent recipient_commit)transfer_callee move=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_decl:
FLOOKUP guest_table commit_name=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [transfer_callee].

Local Lemma commit_operands key account site args:transfer_commit key account site=true ->
calls_here site commit_name args ->args=[Var Local key;Var Local account].
Proof.
intros Mark Call;unfold transfer_commit in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[calls_here]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix V];apply andb_true_iff in Prefix as[_ K].
apply bool_decide_spec in K,V;subst;reflexivity.
Qed.

Local Lemma commit_binds_key {F}(s:state 64 F)operand account key ls rt:
code s=guest_table ->has_word s operand key ->
Qz81.entry_call s commit_name[Var Local operand;Var Local account]commit ls rt ->
has_word (set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Key(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(FLOOKUP(locals s)account)as[v|]in Args;[injection Args as <-|discriminate].
unfold lookup_code in Lookup;rewrite Code,commit_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Local Lemma reached_commit_parent {F}(en caller:state 64 F)mark site:
origins_checked mark (commit_parent mark) no_origin ->
excludes_site(disallowed_parent mark (commit_parent mark))(fun _=>true)move=true ->mark move=false ->
code en=guest_table ->reached move en site caller ->mark site=true ->
exists p,reached move en p caller /\commit_parent mark p=true.
Proof.
intros(Decl & Parents)Root Off Code At Mark.
destruct(reached_incoming mark (commit_parent mark) no_origin Decl Parents move en caller site
Code Root Off At Mark)as(p & s & Visit & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[commit_parent]in Good;apply andb_true_iff in Good as[Left Right].
inversion Edge;subst.
- exists(Seq site p2);split;[exact Visit|unfold commit_parent;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Theorem transfer_commit_reads_its_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->has_word en(strlit "sender")sender ->
has_word en(strlit "recipient")recipient ->reached move en commit seen ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Sender Recipient Visit.
destruct commit_origins_checked as((Decl & Parents) & Root & Only & InRoot &
SenderOrigin & SenderRoot & StableSender & ScopedSender &
RecipientOrigin & RecipientRoot & StableRecipient & ScopedRecipient).
destruct(reached_incoming commit_body_marker no_origin (fun f=>bool_decide(f=commit_name))
Decl Parents move en seen commit Code Root eq_refl Visit eq_refl)
as(site & caller & At & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Invoke:invokes_name commit_name site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(excluded_reach _ _ Only _ _ _ _ Code InRoot At)as Safe.
unfold other_commit in Safe;rewrite Invoke in Safe.
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
destruct(sender_commit site)eqn:From.
- rewrite(commit_operands _ _ _ _ From Call)in Entry.
left;refine(commit_binds_key caller (strlit "sender")(strlit "s")sender ls rt C _ Entry).
destruct(reached_commit_parent en caller sender_commit site SenderOrigin SenderRoot eq_refl Code At From)
as(p & P & Mark).
unfold has_word;rewrite(scoped_slot_sound (strlit "sender")(commit_parent sender_commit)transfer_callee
StableSender move ScopedSender en caller p Code P Mark);exact Sender.
- assert(To:recipient_commit site=true)by(destruct(recipient_commit site);[reflexivity|discriminate Safe]).
rewrite(commit_operands _ _ _ _ To Call)in Entry.
right;refine(commit_binds_key caller (strlit "recipient")(strlit "r")recipient ls rt C _ Entry).
destruct(reached_commit_parent en caller recipient_commit site RecipientOrigin RecipientRoot eq_refl Code At To)
as(p & P & Mark).
unfold has_word;rewrite(scoped_slot_sound (strlit "recipient")(commit_parent recipient_commit)transfer_callee
StableRecipient move ScopedRecipient en caller p Code P Mark);exact Recipient.
Qed.
End Qz1eb8.

Module Qz1eb9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1eb6 Qz1 Qz1eb7 Qzd52 Qz18 Qzdf7 Qze89 Qz2ac Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qz5 Qz12ab Qz8f2 Qz6ac Qz173 Qz1e69 Qz1eb8.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Local Example transfer_writers_checked:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem indexed_transfer_commit_frame {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ forall a,Parameters.scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(transfer_table_bindings_at_reached en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,has_word z(strlit "addr")address /\separated_account_commit_key tx address).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address & Addr & Range).
destruct(returning_indexed_commit_with_separated_key z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New & NewIndexes & NewFloor & NewLinks & High).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) High).
Qed.

Theorem returning_indexed_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run.
exact(proj1(indexed_transfer_commit_frame en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret
M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run)).
Qed.

Theorem indexed_transfer_prefix {F}(en caller:state 64 F)site bs pl rows n bo arr tx log builder msg fence first sender recipient:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall p args,calls_here p(strlit "get_account")args ->
preserves_invocation move_body en R p(strlit "get_account")args) ->
reached move_body en site caller ->transfer_prefix_site site=true ->R caller.
Proof.
intros R Map Ready Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Read At Mark.
refine(returning_transfer_prefix en caller site R Map Ready _
(fun p Good=>returning_sender_store_keeps_indexes en p bs pl rows n bo arr tx log builder msg fence first Map Ready Read Good)
_ At Mark).
- intros s t;exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first).
- intros p f args Allowed Here.
unfold transfer_writer in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[ReadName|CopyName]|WriteName].
+ apply bool_decide_spec in ReadName;subst f;exact(Read p args Here).
+ apply bool_decide_spec in CopyName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(quiet_call_finishes_as_return s t(strlit "acct_copy")args body ls rt r (proj1 Ms)
(proj1(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)(proj1 transfer_writers_checked)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
destruct(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)as(Layout & Indexes & Floor & Links).
exact(returning_account_copy_keeps_indexed_tables z t bs pl rows n bo arr tx log builder msg fence first
ret Ms Layout Indexes Floor Links Run).
+ apply bool_decide_spec in WriteName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(quiet_call_finishes_as_return s t(strlit "modify_state_commit")args body ls rt r (proj1 Ms)
(proj2(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)(proj1(proj2 transfer_writers_checked))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move_body en commit z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
exact(returning_indexed_transfer_commit en z t bs pl rows n bo arr tx log builder msg fence first
sender recipient ret Map
(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run).
Qed.
End Qz1eb9.

Module Qz1eba.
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
Import Qz12a7 Qz82 Qz4f5 Qz1c6 Qzd4 Qz3 Qz1 Qz12a0 Qz18 Qzc20 Qz2ac Qz54 Qz55 Qze1 Qz81 Qz679 Qz5 Qz12ab Qz12b Qz159 Qzddd Qz173 Qz12a8 Qz8f Qz4f.

Open Scope N_scope.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq add_amount(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem returning_receiver_balance_frame {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(returning_binding_state _ _ _ _ _ receiver_balance_suffix s s t ret (reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(returning_sequence (copy_local_account(strlit "r")) _ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(returning_sequence add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(returning_local_call copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(path_code _ _ (proj1 Map) _ _ AtAdd)as C.
rewrite C in L.
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vals fn ls' sh
L (set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:memory_globals sum=memory_globals copied).
{ change(memory_globals(state_frame sum)=memory_globals copied);rewrite Data;exact Pure. }
assert(SumPtr:has_word sum(strlit "r")hp).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(assigned_return_shape copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(returning_sequence (copied_balance_store_at(strlit "r")) _ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n heap_limit)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(copied_balance_store_keeps_older_words sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact Old.
- unfold heap_ptr_at;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(upper_frame_of_copied_balance sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _ (path_mapped _ _ _ _ Map AtCopy) (mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Add (mapped_preserved _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy)))) Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd (seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Write))as AtCommit.
destruct(returning_sequence commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply return_zero_state in Return;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Map) _ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _ (Commit _ _ _ Entered (Same updated (set_locals locals'(dec_clock updated)) eq_refl Updated)Call)).
exact Exit.
Qed.
End Qz1eba.

Module Qz1ebb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1eb6 Qz1 Qz1eba Qz1eb9 Qzd52 Qz7ca Qze0 Qz18 Qzdf7 Qz2ac Qz320 Qz123e Qz55 Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz8f2 Qz6ac Qz173.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.
End Qz1ebb.

Module Qz1ebc.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qz8c3 Qzd65 Qzd4 Qz3 Qz1eb6 Qz1 Qz1298 Qz1282 Qz184 Qz18 Qz129a Qzf19 Qz54 Qz55 Qzed2 Qze97 Qz152e Qz129c Qz1eac Qz5 Qz12ab Qz670 Qzc08 Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qz129d Qz1295 Qz8c5 Qzebc.

Open Scope N_scope.

Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma linked_transaction_read_from_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
linked_transaction_field s tx account_reads ->linked_account_reads s tx.
Proof.
intros Tables (hp & row & Ptr & Field & Linked).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
account_reads(table_address row)Tables read_row Field)
as(h & actual & Heap & _ & Address & (Slot & Width & _) & Ready & _).
assert(Eq:actual=row)by(exact(reusable_address_unique s h hp actual row Ready(proj1 Linked)Address)).
subst actual;exists hp,row;exact(conj Ptr(conj Slot(conj Linked Width))).
Qed.

Theorem indexed_transaction_account_mark_with_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->runtime_set_key s hp row addr) ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables & (Read & Block) & Floor & Links).
destruct Read as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_mark_read s t 8 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en tx(record_offset account_reads)=Word(table_address row)).
{ change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Safe:runtime_set_key en hp row addr).
{ destruct(KeyRange hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(repeat_read_frame s en hp row addr Entry Resident). }
destruct(returning_transaction_key_set_keeps_fields_and_regions en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field (truncate_row_frame s en hp row Entry Linked)
PtrE Align Hi Safe Me T K V Body)as(New & Cells & Kept & Regions).
assert(Layout:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_msg_state_frame fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
{ intros spec Member;exact(linked_transaction_field_data fin t tx spec(f_equal (@memory_globals F)Exit)
(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+ exact(linked_transaction_read_from_layout t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+ exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+ apply(transaction_field_floor_frame en t tx OrderE);intros spec Member.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell en tx(record_offset spec)).
rewrite Exit;exact(Cells _ (field_fit spec Member)).
+ exact LinksT.
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
End Qz1ebc.

Module Qz1ebd.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qzd65 Qz6aa Qzd4 Qzef0 Qz3 Qz1 Qz8d5 Qz4a Qz1298 Qz1281 Qz1ebc Qz184 Qz18 Qzdf2 Qzc0c Qz54 Qz55 Qzed2 Qzefe Qze99 Qze97 Qz152e Qz5 Qz670 Qz12ab Qzc08 Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qzd60 Qz129d Qz8c5 Qzeed Qzebc.

Open Scope N_scope.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp item spec peer:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->gas_cell s bs 72=Word(table_address item) ->reusable_instance_ready s hp item ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address peer) ->
reusable_instance_ready s hp peer ->apart_from(instance_segments peer)item.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Hp Fld BlockItem Member Slot TxItem.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block MemberBlock)
as(pre & selected & post & Old & ((_ & Cell) & _)).
destruct(row_binding_member s tx _ fresh spec Tx Member)
as(earlier & kept & later & Fresh & ((_ & Other) & _)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(gas_cell s bs 72=Word(table_address selected))in Cell.
assert(First:selected=item).
{ apply(reusable_address_unique s hp hp selected item (proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(reusable_address_unique s hp hp kept peer (proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj (map table_address old)(map table_address fresh)Unique(table_address item)
(in_map table_address old item Selected)ltac:(rewrite Equal;exact(in_map table_address fresh peer Kept))).
Qed.

Theorem indexed_block_account_mark_with_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->runtime_set_key s hp row addr) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables & (_ & Block) & Floor & Links).
destruct Block as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_block_mark s t bs (table_address row)ret (proj1 Map)Bs Slot Run)
as(en & fin & value & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en bs 72=Word(table_address row)).
{ change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(RowE:truncate_row en hp row)by(exact(truncate_row_frame s en hp row Entry Linked)).
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
assert(Safe:runtime_set_key en hp row addr).
{ destruct(Supported hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(repeat_read_frame s en hp row addr Entry Resident). }
destruct(runtime_set_with_key en fin bs pl rows n bo arr tx log builder msg fence first
block_fields account_index_table row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)
as(stop & target & Next & Span & Address & Size & New & TablesF & Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain & _ & Byte & _).
assert(Cells:forall off,off+8<=72 ->gas_cell fin tx off=gas_cell en tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->linked_transaction_field fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h & peer & H & Peer & Row).
unfold heap_ptr_at in PtrE,H;rewrite PtrE in H;injection H as <-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(widen_truncate_row fin hp stop peer (proj1 Span)).
apply(truncate_row_segments en fin hp peer Row Domain Byte).
assert(Apart:apart_from(instance_segments peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base & W & Wide & Contents).
destruct(reusable_table_contents_segments en hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment en fin hp row addr(n2w 1)value (proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell). }
assert(BlockF:linked_block_index fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(state_frame en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold gas_cell;rewrite(Keep bs 80).
+ exact Field.
+ left;left;left;split;reflexivity.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(indexed_transfer_tables_same_data fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Exit)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(conj TablesF(conj(conj(linked_transaction_read_from_layout fin bs pl rows n bo arr tx log builder msg fence first
TablesF (LinksF (Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(transaction_field_floor_frame en fin tx OrderE(fun spec Member=>Cells _ (field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End Qz1ebd.

Module Qz1ebe.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz8c3 Qzd65 Qz1c6 Qz8d7 Qz8b7 Qz3 Qz1eb6 Qz1 Qz1ebd Qz1ebc Qz184 Qz18 Qz185e Qze1c Qz2ac Qz54 Qz55 Qzcdb Qz81 Qz152e Qz5 Qz670 Qz12ab Qzc08 Qzf83 Qz159 Qzc06 Qzebc.

Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation block_mark := (function_body guestFn_record_pre_state_read).

Section OptionalAccountFrame.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64)(tracked:word 64->Prop).
Local Abbreviation R := (fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.

Local Lemma frame_keeps_indexes (s t:state 64 F):
state_frame t=state_frame s ->R s ->R t.
Proof.
intro Frame;exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Frame)(f_equal (@memaddrs 64 F)Frame)(f_equal (@be 64 F)Frame)).
Qed.

Hypothesis TxKey:forall (s:state 64 F) hp row,R s ->heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->
truncate_row s hp row ->table_bytes row=20 ->runtime_set_key s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
runtime_set_key s hp row addr.
Hypothesis Owned:forall (s:state 64 F),R s ->forall a,tracked a ->
exists b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len /\contained_word b len a.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
R t /\forall a,tracked a ->memory t a=memory s a.

Local Lemma tracked_kept(s t:state 64 F):
R s ->(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a) ->
forall a,tracked a ->memory t a=memory s a.
Proof.
intros Ready Frame a Track;destruct(Owned s Ready a Track)as(b & len & Region & Cell).
exact(Frame b len a Region Cell).
Qed.

Local Lemma frame_keeps_tracked (s t:state 64 F):
state_frame t=state_frame s ->forall a,tracked a ->memory t a=memory s a.
Proof. intros Frame a _;exact(f_equal(fun st=>memory st a)Frame). Qed.

Local Lemma returning_indexed_block_lookup s t ret:
reached root start block_lookup_tail s ->R s ->has_word s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
destruct(block_lookup_frame_reached_read root start s t addr ret At
(proj1(path_mapped _ _ _ _ Map At))Ptr Run)as[Same|(mark & marked & before & last & value &
AtMark & Entry & Key & Write & ReadEntry & _ & AtRead & Read & Exit)].
- exact(conj(frame_keeps_indexes s t Same Live)(frame_keeps_tracked s t Same)).
- pose proof(frame_keeps_indexes s mark Entry Live)as Rm.
destruct(indexed_block_account_mark_with_frame mark marked bs pl rows n bo arr tx log builder msg fence first
addr value (path_mapped _ _ _ _ Map AtMark)Rm Key (fun hp row=>BlockKey mark hp row AtMark Rm)Write)
as(Updated & KeepMark).
destruct(Witness before last ret AtRead(frame_keeps_indexes marked before ReadEntry Updated)Read)as(Rlast & KeepRead).
split;[exact(frame_keeps_indexes last t Exit Rlast)|].
intros a Track.
rewrite(frame_keeps_tracked last t Exit a Track), (KeepRead a Track),
(frame_keeps_tracked marked before ReadEntry a Track), (tracked_kept mark marked Rm KeepMark a Track).
exact(frame_keeps_tracked s mark Entry a Track).
Qed.

Theorem returning_indexed_optional_with_frame s t ret:
reached root start optional s ->R s ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
pose proof(path_mapped _ _ _ _ Map At)as Ms.
rewrite(proj1 installed_account_marks)in At,Run.
destruct(returning_sequence (mark_read_call 8 "addr") (after_account_mark optional) s t ret eq_refl Run)
as(u & Mark & Tail).
destruct(indexed_transaction_account_mark_with_frame s u bs pl rows n bo arr tx log builder msg fence first addr
Ms Live Ptr (fun hp row=>TxKey s hp row Live)Mark)as(Ru & KeepFirst).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Mark))as AtTail.
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u addr Ptr Mark)as Au.
destruct(optional_mark_branches _ _ u t addr ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- split;[exact(frame_keeps_indexes u t Same Ru)|].
intros a Track;rewrite(frame_keeps_tracked u t Same a Track).
exact(tracked_kept s u Live KeepFirst a Track).
- pose proof(frame_keeps_indexes u mark Entry Ru)as Rm.
assert(Mm:mapped mark).
{ change(mapped(state_frame mark));rewrite Entry;exact Mu. }
destruct(indexed_transaction_account_mark_with_frame mark marked bs pl rows n bo arr tx log builder msg fence first
addr Mm Rm AddrM (fun hp row=>TxKey mark hp row Rm)MarkM)as(Rmarked & KeepSecond).
destruct(returning_indexed_block_lookup marked last value
AtBlock Rmarked (account_mark_keeps_bindings mark marked addr AddrM MarkM)Read)as(Rlast & KeepRead).
split;[exact(frame_keeps_indexes last t Exit Rlast)|].
intros a Track;rewrite(frame_keeps_tracked last t Exit a Track), (KeepRead a Track),
(tracked_kept mark marked Rm KeepSecond a Track), (frame_keeps_tracked u mark Entry a Track).
exact(tracked_kept s u Live KeepFirst a Track).
Qed.
End OptionalAccountFrame.

Section OptionalAccount.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64).
Local Abbreviation R := (fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Hypothesis TxKey:forall (s:state 64 F) hp row,R s ->heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->
truncate_row s hp row ->table_bytes row=20 ->runtime_set_key s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
runtime_set_key s hp row addr.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t.

Theorem returning_indexed_optional_account s t ret:
reached root start optional s ->R s ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros At Live Ptr Run.
refine(proj1(returning_indexed_optional_with_frame root start bs pl rows n bo arr tx log builder msg fence first addr
(fun _:word 64=>False)Map TxKey BlockKey _ _ s t ret At Live Ptr Run)).
- intros u Ready a [].
- intros st fin value Visit Ready Read;split;[exact(Witness st fin value Visit Ready Read)|intros a []].
Qed.
End OptionalAccount.
End Qz1ebe.

Module Qz1ebf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz8d7 Qz6aa Qzd4 Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1ebe Qz1c50 Qz184 Qz18 Qz186f Qz8e9 Qz2ac Qz5d5 Qzd5d Qzed2 Qz81 Qze3 Qze97 Qz152e Qz12ad Qz5 Qz670 Qz12ab Qzc08 Qz1e Qz6a5 Qzf83 Qz159 Qzc06 Qzd60 Qzebc Qz4f.

Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).

Definition separated_block_account_key(bs addr:word 64):=
w2n addr+27<=w2n bs+80 \/(w2n heap_limit<=w2n addr /\w2n addr+20<=dimword 64).

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
w2n bs+80<=w2n(table_address row).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Group & _ & Bounds)
Heap Slot Linked.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)
as(pre & chosen & post & Old & ((_ & Cell) & _)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready & Apart).
assert(Same:chosen=row).
{ apply(reusable_address_unique s hp hp chosen row Ready(proj1 Linked));change(gas_cell s bs 72=Word(table_address chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Head:instance_segments row(table_address row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold segment_apart in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem returning_initialized_indexed_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start optional s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->separated_block_account_key bs addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(TxRange:separated_account_commit_key tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(returning_indexed_optional_account optional s bs pl rows n bo arr tx log builder msg fence first addr
Ms _ _ _ s t ret (reached_root _ _)Live Key Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(table_address row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row
(proj1 Ready)Heap Slot Linked);lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(returning_witness_keeps_indexed_tables input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.

Import Qz184 Qz152e Qz670.

Theorem returning_initialized_indexed_optional_with_message input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start optional s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
R s ->w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->
(forall u hp row,R u ->heap_ptr_at u hp ->leaf_table_slot u tx 8(table_address row) ->
truncate_row u hp row ->table_bytes row=20 ->runtime_set_key u hp row addr) ->
(forall u hp row,reached optional s (function_body guestFn_record_pre_state_read)u ->
R u ->heap_ptr_at u hp ->leaf_table_slot u bs 72(table_address row) ->
truncate_row u hp row ->table_bytes row=20 ->runtime_set_key u hp row addr) ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
refine(returning_indexed_optional_with_frame optional s bs pl rows n bo arr tx log builder msg fence first addr
(contained_word msg 176) Ms TxKey BlockKey _ _ s t ret (reached_root _ _)Live Key Run).
- intros u Ready a Cell.
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & _).
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|].
unfold contained_word in *;lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(returning_witness_keeps_indexed_tables_and_message input ctxt initial k u v lower
bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
End Qz1ebf.

Module Qz1ec0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz922 Qz318 Qz31f Qz44a Qz4f9 Qze78 Qz54 Qze1 Qz31e Qz81 Qz327 Qz5 Qz173.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation account := (function_body guestFn_get_account).
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Definition read_site f b key (p:prog 64):bool :=
match p with DecCall x One n [Var Local k] _ =>
bool_decide(x=b) && bool_decide(n=f) && bool_decide(k=key)
| _=>false end.

Local Definition sender_site := read_site get (strlit "s") (strlit "sender").
Local Definition recipient_site := read_site get (strlit "r") (strlit "recipient").

Local Definition account_wrapper (p:prog 64):bool :=
read_site get_optional (strlit "a") (strlit "addr") p &&
match p with DecCall _ _ _ _ (Seq (If _ call _) (panLang.Return _)) =>
invokes_name (strlit "acct_empty") call
| _=>false end.

Local Definition optional_reader (p:prog 64):bool :=
match p with Seq (panLang.Call _ f [panLang.Load One (Op asm.Add [Var Global x;Const off]);Var Local k;Const one])
(DecCall _ _ g [panLang.Load One (Op asm.Add [Var Global y;Const next]);_] _) =>
bool_decide(f=strlit "htab_set") && bool_decide(g=strlit "htab_get") &&
bool_decide(y=strlit "ts") && bool_decide(next=n2w 16) &&
bool_decide(x=strlit "ts") && bool_decide(off=n2w 8) &&
bool_decide(k=strlit "addr") && bool_decide(one=n2w 1)
| _=>false end.

Local Definition transfer_names:=Eval vm_compute in call_closure 5000 [](Qze78.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition unexpected_read p :=
(invokes_name get_optional p && negb(account_wrapper p)) ||
(invokes_name get p && negb(sender_site p || recipient_site p)).

Local Definition sender_tail :=
match move with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Local Example read_origins_checked:
origins_checked optional_reader no_origin (fun f=>bool_decide(f=get_optional)) /\
origins_checked account_wrapper no_origin (fun f=>bool_decide(f=get)) /\
excludes_site(disallowed_parent optional_reader no_origin)(fun _=>true)move=true /\
excludes_site(disallowed_parent account_wrapper no_origin)(fun _=>true)move=true /\
forallb(excluded_entry unexpected_read transfer_callee)(functions guestAst)=true /\
excludes_site unexpected_read transfer_callee move=true /\
forallb(excluded_entry sender_site transfer_callee)(functions guestAst)=true /\
excludes_site sender_site transfer_callee sender_tail=true /\
transfer_callee get=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example sender_binding:move=DecCall(strlit "s")One get[Var Local(strlit "sender")]sender_tail.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [transfer_callee].

Local Lemma invokes_calls f site args:calls_here site f args ->invokes_name f site=true.
Proof.
destruct site;cbn[calls_here];try contradiction;intros[-> _];apply bool_decide_spec;reflexivity.
Qed.

Local Lemma read_operands f b key p args:
read_site f b key p=true ->calls_here p f args ->
exists tail,p=DecCall b One f[Var Local key]tail /\args=[Var Local key].
Proof.
destruct p;try discriminate;destruct s;try discriminate.
destruct l as[|e[|? es]];try discriminate.
all:destruct e;try discriminate;destruct v;try discriminate.
cbn[read_site calls_here];intros Pass [-> <-].
apply andb_true_iff in Pass as[Left Key];apply andb_true_iff in Left as[Bind _].
apply bool_decide_spec in Bind;apply bool_decide_spec in Key;subst.
eexists;split;reflexivity.
Qed.

Local Lemma initial_sender {F}(en caller:state 64 F)site:
code en=guest_table ->reached move en site caller ->sender_site site=true ->site=move /\caller=en.
Proof.
intros Code Visit Mark.
destruct read_origins_checked as(_ & _ & _ & _ & _ & _ & Closed & Tail & Get).
destruct(reach_first _ _ _ _ Visit)as[(-> & ->)|(? & ? & Step & Rest)];[auto|].
rewrite sender_binding in Step;inversion Step;subst.
- match goal with Entry:Qz81.entry_call en get _ _ _ _|-_ =>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ Code Entry Get)as Safe
end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ Code Step)Safe Rest)as No;congruence.
- pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ Code Step)Tail Rest)as No;congruence.
Qed.

Theorem transfer_account_read_origin {F}(en on:state 64 F)p:
code en=guest_table ->reached move en p on ->account_wrapper p=true ->
exists site caller args ls rt,reached move en site caller /\calls_here site get args /\
Qz81.entry_call caller get args account ls rt /\p=account /\on=set_locals ls(dec_clock caller) /\
((caller=en /\args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\args=[Var Local(strlit "recipient")]).
Proof.
intros Code AtOp Wrapper;destruct read_origins_checked as(_ & (DeclGet & ParentsGet) & _ & RootGet & NoBad & NoRootBad & _).
destruct(reached_incoming account_wrapper no_origin (fun f=>bool_decide(f=get)) DeclGet ParentsGet
move en on p Code RootGet eq_refl AtOp Wrapper)
as(site & caller & AtRead & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Decl:FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & E & Lookup & Tick).
pose proof(mapped_body caller _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ AtRead) Decl Lookup)as ->.
do 5 eexists;repeat first[eassumption|reflexivity|split].
pose proof(excluded_reach _ _ NoBad _ _ _ _ Code NoRootBad AtRead)as Safe.
unfold unexpected_read in Safe;rewrite(invokes_calls _ _ _ Call)in Safe.
destruct(sender_site site)eqn:Sender.
- destruct(initial_sender en caller site Code AtRead Sender)as(_ & ->).
destruct(read_operands _ _ _ _ _ Sender Call)as(_ & _ & ->);left;auto.
- assert(Recipient:recipient_site site=true)
by(destruct(recipient_site site);[reflexivity|apply orb_false_iff in Safe as[_ Bad];discriminate Bad]).
right;exact(read_operands _ _ _ _ _ Recipient Call).
Qed.

Theorem transfer_optional_read_origin {F}(en seen:state 64 F):
code en=guest_table ->reached move en optional seen ->
exists site caller args ls rt op_ls op_rt,
reached move en site caller /\
calls_here site get args /\
Qz81.entry_call caller get args account ls rt /\
Qz81.entry_call (set_locals ls(dec_clock caller)) get_optional
[Var Local(strlit "addr")] optional op_ls op_rt /\
seen=set_locals op_ls(dec_clock (set_locals ls(dec_clock caller))) /\
((caller=en /\ args=[Var Local(strlit "sender")]) \/
exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\
args=[Var Local(strlit "recipient")]).
Proof.
intros Code Visit.
destruct read_origins_checked as((DeclOp & ParentsOp) & (DeclGet & ParentsGet) &
RootOp & RootGet & NoBad & NoRootBad & _).
destruct(reached_incoming optional_reader no_origin (fun f=>bool_decide(f=get_optional)) DeclOp ParentsOp
move en seen optional Code RootOp eq_refl Visit eq_refl)
as(p & on & AtOp & _ & [Off|(f & xs & ols & ort & Name & CallOp & EnterOp & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach _ _ NoBad _ _ _ _ Code NoRootBad AtOp)as Form.
unfold unexpected_read in Form;rewrite(invokes_calls _ _ _ CallOp)in Form.
assert(Wrapper:account_wrapper p=true).
{ destruct(account_wrapper p);[reflexivity|discriminate Form]. }
assert(Operands:xs=[Var Local(strlit "addr")]).
{ assert(Mark:read_site get_optional(strlit "a")(strlit "addr")p=true).
{ unfold account_wrapper in Wrapper;apply andb_true_iff in Wrapper;tauto. }
destruct(read_operands _ _ _ _ _ Mark CallOp)as(_ & _ & Args);exact Args.
}
subst xs.
destruct(transfer_account_read_origin en on p Code AtOp Wrapper)as(site & caller & args & ls & rt & AtRead & Call & Entry & -> & -> & Role).
do 7 eexists;repeat first[eassumption|reflexivity|split].
Qed.
End Qz1ec0.

Module Qz1ec1.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8c9 Qz109e Qz3 Qz18 Qze89 Qz2ac Qz123e Qzf19 Qz81 Qz479 Qze99 Qze97 Qz5 Qz159 Qz173 Qz4f.

Open Scope N_scope.

Local Abbreviation copy_body := (function_body guestFn_acct_copy).




Local Example copy_decl:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
evm_quiet_fn(strlit "acct_copy")=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1ec1.

Module Qz1ec2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1ec1 Qz1c4e Qz3 Qz1 Qz318 Qz44f Qz18 Qze78 Qze89 Qz2ac Qz123e Qzf19 Qze1 Qz31e Qz81 Qz479 Qz12a5 Qze97 Qz5 Qz61b Qz12aa Qze3 Qz1e Qz173.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation account_body := (function_body guestFn_get_account).
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Definition transfer_callees:=Eval vm_compute in call_closure 5000 [](Qze78.callees move_body).
Local Definition in_transfer f:=existsb(fun k=>bool_decide(k=f))transfer_callees.

Local Example recipient_binding_checked:
forallb(excluded_entry recipient_account_site in_transfer)(functions guestAst)=true /\
scoped_slot(strlit "recipient")recipient_account_site in_transfer move_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem transfer_recipient_keeps_its_key {F}(en caller:state 64 F)site key:
code en=guest_table ->reached move_body en site caller ->recipient_account_site site=true ->
has_word en(strlit "recipient")key ->has_word caller(strlit "recipient")key.
Proof.
intros Code Visit Mark Key;unfold has_word.
rewrite(scoped_slot_sound (strlit "recipient")recipient_account_site in_transfer
(proj1 recipient_binding_checked)move_body(proj2 recipient_binding_checked)en caller site Code Visit Mark).
exact Key.
Qed.




Local Opaque evaluate.
End Qz1ec2.

Module Qz1ec3.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz185e Qz54 Qze1 Qz81 Qzf19 Qz1299 Qz1282 Qze99 Qze97 Qz5 Qz1ec0 Qz1ec2.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation account := (function_body guestFn_get_account).
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Example read_declarations:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\
FLOOKUP guest_table get_optional=Some([(strlit "addr",One)],(optional,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma scalar_account_binding {F}(s:state 64 F) f body read_key key ls rt:
code s=guest_table ->
FLOOKUP guest_table f=Some([(strlit "addr",One)],(body,One)) ->
has_word s read_key key ->Qz81.entry_call s f[Var Local read_key]body ls rt ->
has_word (set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Decl Key (vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem transfer_optional_table_rows {F}(en seen:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender:
let R:=fun s=>runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first in
code en=guest_table ->reached move en optional seen ->
has_word en(strlit "sender")sender ->R en ->account_key_phase true en tx sender ->
(forall caller tail,reached move en (DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail)caller ->
exists key,has_word caller(strlit "recipient")key /\R caller /\account_key_phase true caller tx key) ->
exists key,R seen /\account_key_phase true seen tx key /\has_word seen(strlit "addr")key.
Proof.
intros R Code Visit Sender Start SenderPhase Recipient.
destruct(transfer_optional_read_origin en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
set(s:=set_locals op_ls(dec_clock a))in *.
assert(Same:state_frame s=state_frame caller)by reflexivity.
assert(Ca:code a=guest_table)by exact C.
assert(Handoff:forall operand key,has_word caller operand key ->
Qz81.entry_call caller get[Var Local operand]account ls rt ->
R caller ->account_key_phase true caller tx key ->
R s /\account_key_phase true s tx key /\has_word s(strlit "addr")key).
{ intros operand key Key Call Tables Phase;split.
- exact(runtime_msg_state_frame caller s bs pl rows n bo arr tx log builder msg fence first Same Tables).
- split.
+ destruct Phase as[(Linked & Lo & Hi)|Heap].
* left;exact(conj(account_reads_frame caller s tx Same Linked)(conj Lo Hi)).
* right;exact(heap_account_read_frame true caller s tx key Same Heap).
+
exact(scalar_account_binding a get_optional optional (strlit "addr")key op_ls op_rt
Ca (proj2 read_declarations)
(scalar_account_binding caller get account operand key ls rt C (proj1 read_declarations)Key Call) Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- exists sender;exact(Handoff (strlit "sender")sender Sender Entry Start SenderPhase).
- destruct(Recipient caller tail At)as(key & Addr & Tables & Phase).
exists key;exact(Handoff (strlit "recipient")key Addr Entry Tables Phase).
Qed.

Theorem transfer_getter_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->reached move en account seen ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(transfer_account_read_origin en seen account Code Visit eq_refl)as(site & caller & args & ls & rt & At & Here & Enter & _ & -> & Role).
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(scalar_account_binding en get account (strlit "sender")sender ls rt Code(proj1 read_declarations)Sender Enter).
- right;exact(scalar_account_binding caller get account (strlit "recipient")recipient ls rt (path_code _ _ Code _ _ At)(proj1 read_declarations)
(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient)Enter).
Qed.

Theorem transfer_optional_read_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->reached move en optional seen ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(transfer_optional_read_origin en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
assert(Ca:code a=guest_table)by exact C.
assert(Handoff:forall operand key,has_word caller operand key ->
Qz81.entry_call caller get[Var Local operand]account ls rt ->
has_word (set_locals op_ls(dec_clock a))(strlit "addr")key).
{ intros operand key Key Call.
exact(scalar_account_binding a get_optional optional (strlit "addr")key op_ls op_rt
Ca (proj2 read_declarations)
(scalar_account_binding caller get account operand key ls rt C (proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(Handoff (strlit "sender")sender Sender Entry).
- right;apply(Handoff (strlit "recipient")recipient);[|exact Entry].
exact(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient).
Qed.
End Qz1ec3.

Module Qz1ec4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate.

Theorem indexed_transfer_get_account_invocation input ctxt initial k en fin outcome lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
calls_here site get args ->preserves_invocation move en R site get args.
Proof.
intros D start R Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Here s body ls rt r t At Live Enter Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(quiet_call_finishes_as_return s t get args body ls rt r Code (proj2 get_declaration)Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move en account z).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
refine(returning_account_keeps_indexed_tables input ctxt initial k move en z t ret bs pl rows n bo arr tx log builder msg fence first
D Root Entered
(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)
Sponge _ Run).
intros u v value Visit Ready Read.
destruct(transfer_optional_read_address en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(returning_initialized_indexed_optional input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first sender D (reached_trans _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge From SenderRange Read).
- exact(returning_initialized_indexed_optional input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first recipient D (reached_trans _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge To RecipientRange Read).
Qed.

Theorem initialized_indexed_transfer_prefix input ctxt initial k en fin outcome lower site caller
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move en site caller ->transfer_prefix_site site=true ->R caller.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer
Before After Log Cap At Mark.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ intros addr [Older|High];[left;lia|right;exact High]. }
exact(indexed_transfer_prefix en caller site bs pl rows n bo arr tx log builder msg fence first sender recipient
(path_mapped _ _ _ _ Map Root)Live Sender Recipient (Range _ SenderRange)(Range _ RecipientRange)
Order Buffer Before After Log Cap
(fun p args Here=>indexed_transfer_get_account_invocation input ctxt initial k en fin outcome lower p args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Here)At Mark).
Qed.
End Qz1ec4.

Module Qz1ec5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz1ec4 Qz185e Qz129a Qz1282 Qz1299 Qz1293 Qzf13 Qzd65 Qz129f Qz6a5 Qzf19 Qz184 Qzc06 Qz670 Qz159 Qz1ec2 Qze97 Qzc08.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Lemma indexed_account_phase {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
separated_block_account_key bs addr ->account_key_phase true s tx addr.
Proof.
intros (Layout & (Read & _) & Floor & Links) [Older|High];[right|left;exact(conj Read High)].
pose proof Layout as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
destruct Read as(hp & row & H & Slot & Ready & Width).
exists hp,row;refine(conj H(conj Slot(conj Ready(conj Width _)))).
unfold heap_read_key,first_read_key,relative_table_key;left;rewrite Width.
pose proof(Floor (Build_record_table 8 20 24 32)(table_address row)
(or_introl eq_refl)(proj2 Slot))as Sep;clear - Older BsTx Sep;lia.
Qed.
Theorem initialized_transfer_optional_rows input ctxt initial k en fin outcome lower seen
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move en (function_body guestFn_get_account_optional) seen ->
exists addr,runtime_message_tables seen bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true seen tx addr /\has_word seen(strlit "addr")addr.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Visit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Root)as Code.
apply(transfer_optional_table_rows en seen bs pl rows n bo arr tx log builder msg fence first sender Code Visit Sender
(proj1 Live)(indexed_account_phase en bs pl rows n bo arr tx log builder msg fence first sender Live SenderRange)).
intros caller tail At;exists recipient.
split;[exact(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient)|].
pose proof(initialized_indexed_transfer_prefix input ctxt initial k en fin outcome lower _ caller
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At eq_refl)as Ready.
exact(conj(proj1 Ready)(indexed_account_phase caller bs pl rows n bo arr tx log builder msg fence first recipient Ready RecipientRange)).
Qed.
End Qz1ec5.

Module Qz1ec6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz109d.
Import Qz3 Qz1eb6 Qz1 Qz1eba Qz1eb9 Qzd52 Qz7ca Qze0 Qz18 Qzdf7 Qz2ac Qz320 Qz123e Qz55 Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz8f2 Qz6ac Qz173.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qz109e Qz1eb7 Qz12aa Qz12a9 Qzddd Qz159 Qz4f Qz150a Qze89 Qz473.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qzd7f Qz54.
Local Opaque guest_table.
Theorem returning_transfer_observed {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,calls_here p getter args ->preserves_invocation move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(checked_prefix_path _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(returning_transfer_prefix en s receiver_balance_suffix R M Init Same _ _ Found (orb_true_intro _ _ (or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R M Init Same Read At)as Before.
destruct(returning_sender_store_globals en x y p outcome M (fun pre At=>Heap _ (Before pre At)) Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _ (path_mapped _ _ _ _ M Entry) (mapped_preserved _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry) Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(returning_account_copy_heap_frame u y h v Mx Ptr Al Max Body)as Frame.
destruct(acct_copy_range u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n heap_limit<=w2n a)in A;lia. }
apply(Carry u y h _ Mx (mapped_preserved _ _ _ _ Body Mx) Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v (entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Rx) Body). }
assert(End:R last).
{ refine(returning_receiver_balance_frame s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qz1ec6.

Module Qz1ec7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Qz1ec4 Qz1ec5 Qz1ec6 Qz12a0 Qz150a Qz185e Qz1e26 Qz186f Qz8d7 Qz55 Qz54.
Import Parameters.
Theorem initialized_indexed_move_high input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call start move en ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
scratchStart<=w2n a ->returning_witness_read_cell move en a ->R fin /\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ memory x a=memory en a).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ now rewrite(f_equal fst Same:memory y=memory x).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ now rewrite(Upper a High).
- intros site args Here x body ls rt r y At (Tables & Word) Enter Run Flow;split.
+ exact(indexed_transfer_get_account_invocation input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first
sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x body ls rt r y At Tables Enter Run Flow).
+ pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
assert(Optional:returning_optional_account_cell_from move en a).
{ intros u last rv Seen Read.
destruct(initialized_transfer_optional_rows input ctxt initial k en fin _ lower u bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Seen)
as(key & Ready & Phase & Addr).
exact(returning_optional_account_high move en u last key rv a bs pl rows n bo arr tx log builder msg fence first
M Seen Ready Phase Addr High Witness Read). }
exact(eq_trans(initialized_scoped_get_account_keeps_high input ctxt initial k move en (set_locals ls(dec_clock x)) y v a D Root Optional
(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) High Run) Word).
- intros u last rv Seen (Ready & Word) Run.
destruct(indexed_transfer_commit_frame en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Range _ SenderRange)(Range _ RecipientRange) Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(eq_trans(Upper a High)Word)).
Qed.
End Qz1ec7.

Module Qz1ec8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd4 Qz3 Qz1 Qz18 Qz2ac Qz3dc Qz12a1 Qz55 Qze1 Qz31e Qz81 Qz5.

Local Lemma loaded_message_field {F}(s:state 64 F)msg offset value:
has_word s(strlit "msg")msg ->memaddrs s(msg+n2w offset)%w ->
gas_cell s msg offset=panSem.Word value ->
eval s(panLang.Load One(increment(strlit "msg")(n2w offset)))=Some(ValWord value).
Proof.
intros Msg Domain Cell.
cbn[eval];rewrite(increment_eval _ _ _ _ Msg);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|contradiction].
unfold gas_cell in Cell;rewrite Cell;reflexivity.
Qed.

Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(function_body guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem prologue_transfer_addresses {F}(en caller:state 64 F)site args body ls rt ev msg from dst:
mapped en ->reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->
gas_cell en ev 112=panSem.Word msg ->
memaddrs en(msg+n2w 16)%w ->gas_cell en msg 16=panSem.Word from ->
memaddrs en(msg+n2w 32)%w ->gas_cell en msg 32=panSem.Word dst ->
Qz81.entry_call caller(strlit "move_ether")args body ls rt ->
let entry:=set_locals ls(dec_clock caller)in
body=function_body guestFn_move_ether /\memory_globals entry=memory_globals en /\
has_word entry(strlit "sender")from /\has_word entry(strlit "recipient")dst.
Proof.
intros Map At Called Ev Domain Msg FromDomain Sender ToDomain Recipient Enter entry.
pose proof(path_mapped _ _ _ _ Map At)as Mc.
pose proof(prologue_move_memory en caller site args(proj1 Map)At Called)as Same.
pose proof(prologue_move_operands en caller site args(proj1 Map)At Called)as ->.
assert(Loc:has_word caller(strlit "msg")msg).
{ exact(prologue_move_message en caller site _ msg(proj1 Map)At Called
(prologue_loads_message _ _ _ Ev Domain Msg)). }
assert(Dom:memaddrs caller=memaddrs en)by(rewrite(proj2 Mc),(proj2 Map);reflexivity).
assert(Mem:memory caller=memory en)by exact(f_equal fst Same).
assert(A:eval caller(panLang.Load One(increment(strlit "msg")(n2w 16)))=Some(ValWord from)).
{ apply(loaded_message_field _ msg 16);[exact Loc|now rewrite Dom|unfold gas_cell;now rewrite Mem]. }
assert(B:eval caller(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord dst)).
{ apply(loaded_message_field _ msg 32);[exact Loc|now rewrite Dom|unfold gas_cell;now rewrite Mem]. }
destruct Enter as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite A,B in Args.
destruct(eval caller(Var Local(strlit "v")))as[value|]in Args;[injection Args as <-|discriminate].
destruct prologue_move_decl as(amount & Decl).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end.
2:discriminate Lookup.
injection Lookup as <- <- _.
split;[reflexivity|split;[exact Same|]].
unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End Qz1ec8.

Module Qz1ec9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz458 Qz8d7 Qz3 Qz60f Qz2f2 Qz318 Qz459 Qz2db Qz332 Qz44a Qz45c Qz453 Qz18 Qze78 Qz67 Qz454 Qz3dc Qze1 Qz81 Qz5 Qze82 Qz12a6 Qz1e Qz44d Qz4f.

Open Scope N_scope.

Import Qz187c.

Import Qz6f8 Qz450 Qz6ab Qz23 Qzaac Qz8e9 Qz5d5 Qz187b Qze3.

Theorem returning_prologue_witness_separate input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock t ->
reached Qz1e.entry_call start prologue en ->
reached prologue en after_block_read s ->scratchStart<=w2n a ->
scratch_order(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
pose proof(Qz450.declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Pro Read)as Visit.
destruct(prologue_witness_scratch_cap en s (w2n a)Code Order Read)as(fp & sp & Fp & Sp & Range).
destruct(reached_account_witness_heap start s Map Base Visit)as(hp & Heap & _ & Fit & _).
destruct nibble_global_sources as(Only & Observe & Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D)as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf & Buf & End).
exact(reached_witness_high_cell input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp (proj2 Range) Releases Pairs Low Buf ltac:(lia)Run).
Qed.
End Qz1ec9.

Module Qz1eca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd65 Qz4f5 Qzd4 Qz3 Qz16e2 Qz16e8 Qz1 Qz318 Qz16a Qz4a Qz18 Qze78 Qz9d Qze89 Qz2ac Qz123e Qz54 Qz55 Qze1 Qz31e Qze38 Qz81 Qz479 Qzefe Qze97 Qz129c Qz5 Qz670 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz173 Qz8c5 Qz4f.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem returning_clear_storage_mark_keeps_transaction_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret off:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
off+8<=72 ->gas_cell t tx off=gas_cell s tx off.
Proof.
intros Map Layout Visit Run Fit.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Hi0 & Bs & Tx & Fence & Msg & First & Block & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72).
{ left;right;split;reflexivity. }
destruct(Bounds tx 72 Own)as(Low & Width & End).
subst tab;unfold gas_cell.
apply(reusable_set_segment s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run tx 72);try assumption.
- exact(proj1(apart_as_segments _ _)Apart tx 72 Own).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Theorem outer_table_field_at_storage_delete {F}(en s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first:
mapped en ->runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
w2n(block_key_address bs)+64<=w2n tx ->
(forall z,reached clear_storage en table_set z ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first) ->
(forall z,reached clear_storage en sk_make z ->
FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))) ->
reached clear_storage en journal_del s ->
gas_cell s tx 32=gas_cell en tx 32.
Proof.
intros Map Layout Buffer Tables Key Visit.
assert(TxFit:w2n tx+72<=dimword 64).
{ destruct Layout as(hp & xs & ys & zs & Ptr & Align & Hi & Bs & Tx & Fence & Msg & First & _).
pose proof(w2n_lt hp);lia. }
destruct(clear_storage_delete_reached_caller en s (proj1 Map)Visit)
as(site & caller & At & Mark & Entry).
set(P:=fun z:state 64 F=>gas_cell z tx 32=gas_cell en tx 32).
assert(Same:forall u v,memory_globals v=memory_globals u ->P u ->P v).
{ intros u v Data Old;unfold P,gas_cell in *;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed & Check).
assert(Before:P caller).
{ refine(reached_prefix_sound delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en site caller (proj1 Map)(reached_root _ _)eq_refl At Mark).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good u v out
(path_code _ _ (proj1 Map) _ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(path_code _ _ (proj1 Map) _ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ Live).
exact(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(ret & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
unfold P;rewrite(returning_clear_storage_mark_keeps_transaction_cell en z v bs pl rows n bo arr tx
log builder msg fence first ret 32 Map(Tables z AtBody)AtBody Run ltac:(lia));exact Live.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(ret & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(storage_key_range z v (block_key_address bs)ret Code (Key z AtBody)
ltac:(pose proof(w2n_lt tx);lia)Run)as(_ & Words).
unfold P,gas_cell;rewrite Words.
* exact Live.
* right;rewrite frame_slot_offset by lia;lia. }
change(gas_cell(state_frame s)tx 32=gas_cell en tx 32);rewrite Entry;exact Before.
Qed.
End Qz1eca.

Module Qz1ecb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz64f Qz81 Qz54 Qz55 Qz4f5 Qze1 Qz5 Qz3.

Open Scope N_scope.

Local Definition set_body:=function_body guestFn_set_account.
Local Definition delete_storage_body:=function_body guestFn_destroy_storage.
Local Definition destroy_body:=function_body guestFn_destroy_account.
Local Definition commit_body:=function_body guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control (fun _=>false)account_writes destroy_body=true /\
checked_frame_control (fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP guest_table(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP guest_table(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Definition returning_account_write_cells {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=set_body \/body=delete_storage_body) ->reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.

Theorem returning_modify_state_commit_frame {F} root(start s t:state 64 F)a ret:
code start=guest_table ->returning_account_write_cells root start a ->
reached root start commit_body s ->evaluate(commit_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code Writes Visit Run.
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_leaf_declarations as(SetDecl & StorageDecl & DestroyDecl).
assert(Leaf:returning_frame_calls root start P account_writes).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold account_writes in Allowed;apply orb_true_iff in Allowed as[Name|Name];
apply bool_decide_spec in Name;subst f;unfold lookup_code in Lookup;
[rewrite SetDecl in Lookup|rewrite StorageDecl in Lookup];
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup|injection Lookup as <- _ _|discriminate Lookup];
unfold P in *;change(memory v a=memory s a).
- rewrite(Writes _ _ _ _ (or_introl eq_refl)At Eval);exact Before.
- rewrite(Writes _ _ _ _ (or_intror eq_refl)At Eval);exact Before. }
assert(Commit:returning_frame_calls root start P commit_calls).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold commit_calls in Allowed;repeat rewrite orb_true_iff in Allowed;destruct Allowed as[[LeafName|Destroy]|Pure].
- exact(Leaf _ _ _ _ _ LeafName Lookup _ _ _ At Eval Before).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite DestroyDecl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control root start P Code(fun _=>false)account_writes Leaf
ltac:(intros p No;discriminate No)destroy_body(proj1 commit_control_checked)
u v _ At Eval Logic.I Before).
- pose proof(path_code _ _ Code _ _ At)as Cu.
pose proof(arithmetic_reader_sound 8 f Pure vs body ls rt Lookup u v _ Cu Eval)as Same.
unfold P in *;change(memory v a=memory s a).
pose proof(f_equal fst Same)as Mem;change(memory v=memory u)in Mem;rewrite Mem;exact Before. }
exact(checked_normal_frame_control root start P Code(fun _=>false)commit_calls Commit
ltac:(intros p No;discriminate No)commit_body(proj2 commit_control_checked)
s t _ Visit Run Logic.I eq_refl).
Qed.

Import SourceSemantics Parameters.
Import Qz1e Qz450 Qz18 Qz23 Qz2ac Qz6ac Qzaa7 Qz17b Qz173 Qze3.




















Local Transparent guest_table.
End Qz1ecb.

Module Qz1ecc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz4f5 Qzd4 Qz3 Qz1e6a Qz1ea6 Qz1eca Qz1 Qz16a Qzd52 Qz18 Qz9d Qz2ac Qz54 Qz55 Qze1 Qz81 Qz64f Qze97 Qze3 Qz5 Qz8f2 Qz6ac Qz173 Qz1ecb Qz4f.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation set_account := (function_body guestFn_set_account).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Definition journal_binding {F}(s:state 64 F)log:Prop:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Definition storage_clear_tables {F}(s:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
R s /\(forall z,reached clear_storage s table_set z ->R z) /\
(forall z,reached clear_storage s storage_key z ->
FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))) /\
(forall z,reached clear_storage s journal_del z ->R z /\journal_binding z log).

Local Definition is_mark f:=bool_decide(f=strlit "htab_set").
Local Definition is_key f:=bool_decide(f=strlit "sk_make").
Local Definition is_jdel f:=bool_decide(f=strlit "jdel").
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Definition clear_callee f:=arithmetic_reader 10 f||is_mark f||is_key f||is_jdel f.

Local Example commit_high_control:
checked_frame_control(fun _=>false)clear_callee clear_storage=true /\
checked_frame_control(fun _=>false)is_jset set_account=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_high_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)) /\
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(journal_set,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.

Theorem returning_clear_storage_keeps_high_cell {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>runtime_message_tables state bs pl rows n bo arr tx log builder msg fence first in
mapped s ->storage_clear_tables s R bs log ->w2n bs+80<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros R Map (Layout & Marks & Key & Deletes) Before After Buffer High Run.
pose proof Layout as(hp & xs & ys & zs & H & Al & Hi & Bs & Tx & Fence & Msg & First & _ & Ts & _).
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_high_decls as(SetDecl & KeyDecl & DeleteDecl & _).
assert(Callees:returning_frame_calls clear_storage s P clear_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Keep.
unfold clear_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|Mark]|Make]|Delete].
- pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
pose proof(@arithmetic_reader_sound F 10 f Pure vs body ls sh Lookup u v _ Code Eval)as Same.
change(memory v a=memory s a);rewrite(f_equal fst Same:memory v=memory u);exact Keep.
- unfold is_mark in Mark;apply bool_decide_spec in Mark;subst f.
unfold lookup_code in Lookup;rewrite SetDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
change(memory v a=memory s a).
rewrite(returning_clear_storage_mark_keeps_high_cell s u v bs pl rows n bo arr tx log builder msg
fence first value a Map(Marks u Visit)Visit Eval High);exact Keep.
- unfold is_key in Make;apply bool_decide_spec in Make;subst f.
unfold lookup_code in Lookup;rewrite KeyDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
destruct(storage_key_range u v (block_key_address bs)value Code (Key u Visit)
ltac:(pose proof(w2n_lt hp);lia)Eval)as(_ & Words).
change(memory v a=memory s a);rewrite Words;[exact Keep|right;change scratchStart with (w2n heap_limit)in High;lia].
- unfold is_jdel in Delete;apply bool_decide_spec in Delete;subst f.
unfold lookup_code in Lookup;rewrite DeleteDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes u Visit)as(Tables & Log & Cap).
pose proof(outer_table_field_at_storage_delete s u bs pl rows n bo arr tx log builder msg fence first
Map Layout Buffer Marks Key Visit)as Outer.
change(memory v a=memory s a).
rewrite(returning_clear_storage_delete_keeps_high_cell s u v bs pl rows n bo arr tx log builder msg
fence first value a Map Tables Ts Outer Before After Log Cap Visit Eval High);exact Keep. }
exact(checked_normal_frame_control clear_storage s P (proj1 Map)(fun _=>false)clear_callee
Callees ltac:(intros p No;discriminate No)clear_storage(proj1 commit_high_control)
s t _ (reached_root _ _)Run Logic.I eq_refl).
Qed.

Definition commit_layout_sites {F}(en:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
(forall u,reached commit en journal_set u ->R u /\journal_binding u log) /\
(forall u,reached commit en clear_storage u ->storage_clear_tables u R bs log).

Theorem returning_commit_keeps_high_cell_from_tables {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>runtime_message_tables state bs pl rows n bo arr tx log builder msg fence first in
mapped en ->commit_layout_sites en R bs log ->w2n bs+80<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros R Map (Journal & Clear) Before After Buffer High Run.
refine(returning_modify_state_commit_frame commit en en t a ret (proj1 Map) _ (reached_root _ _)Run).
intros body u v value [->| ->] Visit Eval.
- set(P:=fun z:state 64 F=>memory z a=memory u a).
assert(Setter:returning_frame_calls set_account u P is_jset).
{ intros f vs p ls rt Allowed Lookup s z rv At Run' Keep.
unfold is_jset in Allowed;apply bool_decide_spec in Allowed;subst f.
unfold lookup_code in Lookup;rewrite(proj2(proj2(proj2 commit_high_decls)))in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Within.
destruct(Journal s Within)as(Tables & Log & Cap).
change(memory z a=memory u a).
rewrite(returning_commit_jset_keeps_high_cell en s z bs pl rows n bo arr tx log builder msg fence
first rv a Map Tables Before After Log Cap Within Run' High);exact Keep. }
exact(checked_normal_frame_control set_account u P (path_code _ _ (proj1 Map) _ _ Visit)
(fun _=>false)is_jset Setter ltac:(intros p No;discriminate No)set_account(proj2 commit_high_control)
u v _ (reached_root _ _)Eval Logic.I eq_refl).
- exact(returning_clear_storage_keeps_high_cell u v bs pl rows n bo arr tx log builder msg fence
first value a (path_mapped _ _ _ _ Map Visit)(Clear u Visit)Before After Buffer High Eval).
Qed.
End Qz1ecc.

Module Qz1ecd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8d7 Qz3 Qz60f Qz1 Qz23 Qz1ecc Qzd52 Qz18 Qz186f Qz18bc Qz185e Qz2ac Qz5d5 Qz18bd Qz3dc Qz1ec9 Qze1 Qz31e Qz81 Qze97 Qz8f2 Qze3 Qz5 Qz1e Qz173 Qz1e26.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).

Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Definition reached_transfer_table_frames {F}(en:state 64 F):Prop:=
(forall s t value,
reached move_body en commit s ->
evaluate(commit,s)=(Some(panSem.Return value),t) ->
exists bs pl rows n bo arr tx log builder msg fence first,
commit_layout_sites s
(fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first)bs log /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\w2n(block_key_address bs)+64<=w2n tx) /\
(forall s t value,
reached move_body en optional_body s ->
evaluate(optional_body,s)=(Some(panSem.Return value),t) ->
exists key bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true s tx key /\has_word s(strlit "addr")key).

Definition reached_prologue_transfer_table_frames {F}(en:state 64 F):Prop:=
forall move,reached prologue en move_body move ->reached_transfer_table_frames move.

Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],(move_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem prologue_transfer_scopes_from_table_frames input ctxt initial k en r fin a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->
lower<=clock fin ->scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->
reached_prologue_transfer_table_frames en ->
prologue_transfer_scopes start en a.
Proof.
intros D start Earlier Saved Pro Whole Low Above Order Rows site s args body ls rt At Called Entry Global.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
destruct prologue_move_decl as(amount & Decl).
pose proof Entry as(vs & Args & Look & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ At)Decl Look)as ->.
set(move:=set_locals ls(dec_clock s))in *.
assert(Within:reached prologue en move_body move).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(path_mapped _ _ _ _ Map Global)as Mm.
destruct(Rows move Within)as(Commit & Optional).
assert(Witness:returning_witness_read_cell move_body move a).
{ intros u v value Visit Run.
pose proof(reached_trans _ _ _ _ _ _ Within Visit)as Actual.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Actual Whole Run)as Time.
exact(returning_prologue_witness_separate input ctxt initial k en u v value a lower
D Earlier Saved ltac:(lia) Pro Actual Above Order Run). }
intros fn u v value [->| ->] Visit Run.
- refine(initialized_scoped_get_account_keeps_high input ctxt initial k move_body move u v value a
D Global _ Visit Above Run).
intros entry last result ReadAt Eval.
destruct(Optional entry last result ReadAt Eval)
as(key & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Tables & Phase & Addr).
exact(returning_optional_account_high move_body move entry last key result a bs pl rows n bo arr tx
log builder msg fence first Mm ReadAt Tables Phase Addr Above Witness Eval).
- destruct(Commit u v value Visit Run)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Layout & Before & After & Buffer).
exact(returning_commit_keeps_high_cell_from_tables u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Mm Visit) Layout Before After Buffer Above Run).
Qed.
End Qz1ecd.

Module Qz1ece.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz3 Qz1 Qz318 Qz8c Qz1af Qz44a Qze78 Qz67 Qz18bd Qz3dc Qze1 Qz31e Qz81 Qz330 Qz5.

Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000 [](Qze78.callees prologue_dispatch).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(excluded_entry move_site dispatch_name)(functions guestAst)=true /\
excludes_site move_site dispatch_name prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(Qz1.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match prologue_prefix with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
prologue_prefix=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma zero_transfer_guard {F}(en:state 64 F)msg:
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
eval(prologue_entry en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=prologue_entry en msg).
pose proof(increment_eval s (strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(read_stored_scalar s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s (panLang.Load One(Qz1.increment(strlit "msg")(n2w 136)))
with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0) then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.

Theorem zero_transfer_excludes_move_ether {F}(en caller:state 64 F)site args ev msg:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:move_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(prologue_loads_message en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(gas_load _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=prologue_entry en msg)in *.
destruct(reach_first _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>
is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;
rewrite Off in Tested;injection Tested as <-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(excluded_reach move_site dispatch_name Closed prologue_dispatch at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Qz1ece.

Module Qz1ecf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.

Open Scope N_scope.

Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.

Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.




Definition transfer_above_cursor {F}(en:state 64 F):=forall a,scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->transfer_call_frame en a.
End Qz1ecf.

Module Qz1ed0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qz54 Qz14f9 Qz12a1 Qze50.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.






Import Qz1ecd Qz1ecf Qz1bd8 Qz60b Qz3e2 Qz18b3 Qz1ba3 Qz60e.
End Qz1ed0.

Module Qz1ed1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e50 Qz1e51 Qz1d56 Qz6ad Qz876 Qz32a Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qz31e Qz8f2 Qz450 Qz23 Qze97 Qz4f Qz12ab Qzdf7 Qz10d5 Qz16e8 Qz1ead Qz31f Qz12a3 Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1e51 Qz1d56 Qzcca Qzce7 Qz6ad Qz876 Qz8e6 Qz32a Qz8eb Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qz8f2 Qz6ac Qzd54 Qz450 Qz23 Qze97 Qz4f Qz3dc Qz1ed0 Qz12ab Qz1ebf Qz10d5 Qzdf7 Qz8f3.
Import Qz1ea4 Qz1d68 Qz16e2 Qz1541 Qz1d62 Qz173 Qzab0 Qz1d57 Qz1d63 Qzf0d Qzd52 Qz8c5 Qz6a5 Qz1543 Qz184 Qzd4 Qz105f Qzd65 Qzd5d.
Definition registered_destroy_entry {F}(en:state 64 F):=exists bs pl rows n bo arr tx log builder msg fence first,
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log).
End Qz1ed1.

Module Qz1ed2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d63 Qz1d62 Qz1d58 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz150a Qzfcf SiteEm Qz1010 Qz1218 Qz81 Qz31e Qze1 Qz1e Qz18 Qz3 Qz5 Qz2ac Qz1270 Qz101e.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d64 Qz1d67 Qz1541 Qz1543 Qz31f Qz318 Qz173 Qz105f Qze3.

Import Qz1ea4 Qz1ed1 Qz1d69 Qz8c Qz1d4a Qz123d Qz101e Qz1270 Qze97 Qzd65 Qzf0d Qz1e51.
Definition destruction_mark_setter(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with
|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&(w2n off=?24)
|_=>false end
|_=>false end.
Example destruction_mark_scope:
forallb(fun p=>negb(destruction_mark_setter p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(destruction_mark_setter p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1ed2.

Module Qz1ed3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e50 Qz1d56 Qzcca Qz6ad Qz876 Qz8e6 Qz32a Qz8eb Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qze3 Qz31e Qz8f2 Qz6ac Qz3ac Qz333 Qz1aaa Qz1aab Qzd52 Qzd54 Qz450 Qz23 Qze97 Qz4f.
Open Scope N_scope.
Local Opaque evaluate.

Import Qzab0 Qz1e51.
Example delegation_requires_initialized_tables:
before_cut tail_marker ProofBatch0085.Qz1d56.journal_entry_mark
ProofBatch0085.Qz1d56.before_journal_name deleg_body=false.
Proof. vm_compute;reflexivity. Qed.

Theorem delegation_storage_key input ctxt s0 k en p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->reached deleg_body en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Local Bs Ts Pos;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good delegation_requires_initialized_tables Root)as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(log & Lo & Hi & _).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End Qz1ed3.

Module Qz1ed4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qz144e Qz101e Qz1011 Qz150 Qz2ac Qzcde Qz55 Qz4f5 Qz81 Qze1 Qz5 Qz3 Qz1010 Qz1218 Qz1019 Qzcdf Qz16a Qz173 Qz8c3 Qz10ff Qze3 Qz18 Qz9d Qz159 Qz40 Qz67 Qz6a4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz123d Qz1e4f Qzc08 Qz8c2 Qz1d4a Qz31e Qzdee Qzf0d Qze98 Qz159 Qz1270 Qze97 Qz8c5 Qzd60 Qz8d8 Qz1c3 Qzefe Qz4a Qz670 Qz8c Qzd4 Qz184 Qz2ac Qz6a5 Qz1 Qz4f Qzd64 Qzddd Qzc0c Qz17ca Qz8b7 Qzd62.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem code_mark_ready {F}(s u:state 64 F) q args buf bs tx msg fence first owns bytes b ls rt:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->owns buf bytes ->52<=bytes ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n tx ->
lreach getcode s q u ->calls_here q(strlit "htab_set")args ->
Qz81.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,set_ready(set_locals ls(dec_clock u))hp r.
Proof.
intros M Tables O Len Sk Gap At Here Enter.
destruct(code_mark_prefix s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia) At Here)as(-> & K & G & D & B & Write).
destruct Here as(_ & <-).
destruct Tables as(hp & os & fs & ws & H & Al & Cap & _ & Room & _ & _ & _ & _ & Ts & _ & Tx & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & target & post & Where & (Slot & _)).
assert(T:List.In target((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left).
destruct(proj1 Rows target T)as((Base & Width & Wide & Live) & Away).
assert(SlotU:leaf_table_slot u tx 40(table_address target)).
{ destruct Slot as(Dom & Cell);split;[now rewrite D|]. unfold gas_cell;rewrite Write;[exact Cell|right;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 0%nat(strlit "t")(record_table_load(strlit "ts")40)
(proj1 Mu) Enter hs_lookup eq_refl eq_refl)as(tab & _ & Rd & Tab).
rewrite(record_table_loaded u (strlit "ts") tx 40 _ ltac:(rewrite G;exact Ts) SlotU)in Rd;injection Rd as <-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s _ hp hp _ _ _ (table_lanes target) _ Live (N.le_refl _) Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away buf bytes c n O Seg);unfold contained_word in Cell;unfold segment_apart in Away;lia.
Qed.
End Qz1ed4.

Module Qz1ed5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e50 Qz1d56 Qzcca Qz6ad Qz876 Qz8e6 Qz32a Qz8eb Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qze3 Qz31e Qz8f2 Qz6ac Qz3ac Qz333 Qz1aaa Qz1aab Qzd52 Qzd54 Qz450 Qz23 Qze97 Qz4f.
Open Scope N_scope.
Local Opaque evaluate.

Import Qzab0 Qz1e51.
Import Qz1ed3 Qz1e55 Qz1ed4 Qz2ac Qz1270 Qz8c Qzf0d Qz1d57 Qz1010.
Definition code_mark_registration {F}(en:state 64 F):=forall u,reached deleg_body en(function_body guestFn_get_code)u ->
exists bs tx msg fence first owns bytes,runtime_tables_owning u bs tx msg fence first owns /\
owns(block_key_address bs)bytes /\52<=bytes.

Theorem registered_code_mark input ctxt s0 k en site s key value b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->code_mark_registration en ->reached deleg_body en site s ->
calls_here site(strlit "htab_set")[gas_load(strlit "ts")40;key;value] ->
Qz81.entry_call s(strlit "htab_set")[gas_load(strlit "ts")40;key;value]b ls rt ->
exists hp row,set_ready(set_locals ls(dec_clock s))hp row.
Proof.
intros D start Root Rows At Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Mark:code_operand site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(delegated_code_site code_operand en s site(proj1 delegated_code_check)(proj2 delegated_code_check)(proj1 Me)At Mark)
as(u & Prior & Path).
destruct(Rows u Prior)as(bs & tx & msg & fence & first & owns & len & Tables & O & Fit).
pose proof Tables as(hp & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & Bs & Ts & _).
destruct(delegation_storage_key input ctxt s0 k en _ u bs tx D Root Prior Bs Ts Pos)as(Sk & End).
exact(code_mark_ready u s site _ (block_key_address bs) bs tx msg fence first owns len b ls rt (path_mapped _ _ _ _ Me Prior)
Tables O Fit Sk ltac:(lia) Path Here Enter).
Qed.
End Qz1ed5.

Module Qz1ed6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e9a Qz1d98 Qz1e98 Qz1d72 Qz1d71 Qz1ea3 Qz1d6c Qz1d54 Qz1ed2 Qz8c Qz1ed1 Qz1ea4 Qz1e51 Qz1d65 Qz1d69 Qz1d68 Qz1d64 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz81 Qz31e Qze1 Qz1e Qzf0d Qzd52 Qz18 Qz3 Qz5 Qze3 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1ed5.
Definition external_setter_rows {F}(en:state 64 F)(needs_row:exp 64->Prop):=
forall site s x key value b ls rt,reached deleg_body en site s ->
calls_here site(strlit "htab_set")[x;key;value] ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
Qz81.entry_call s(strlit "htab_set")[x;key;value]b ls rt ->pair_setter site=false ->x<>gas_load(strlit "ts")24 ->x<>gas_load(strlit "ev")168 ->needs_row x ->setter_row_input s(set_locals ls(dec_clock s))x.

Definition authorization_source_rows {F}(en:state 64 F):=
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->registered_destroy_entry writer) /\
warm_registration en /\physical_writer_inputs en /\
(external_setter_rows en (fun _=>True) \/
code_mark_registration en /\external_setter_rows en (fun x=>x<>gas_load(strlit "ts")40)).

Import SourceSemantics Parameters.
Import Qz625 Qz450 Qz23 Qzcfc Qzbcc Qz63.
End Qz1ed6.

Module Qz1ed7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e9a Qz1d98 Qz1e98 Qz1d72 Qz1d71 Qz1ea3 Qz1d6c Qz1d54 Qz1ed2 Qz8c Qz1ed1 Qz1ea4 Qz1e51 Qz1d65 Qz1d69 Qz1d68 Qz1d64 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz81 Qz31e Qze1 Qz1e Qzf0d Qzd52 Qz18 Qz3 Qz5 Qze3 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1ed5.
Import Qz1e4d Qz1ed6 Qz1d66 Qz15b0 Qz159 Qz31e Qz1010 Qz1218 Qz123d Qz101e.

Definition account_mark_registration {F}(en:state 64 F):=forall g u,In g account_mark_names ->reached deleg_body en(bodyof g)u ->
exists bs tx msg fence first owns,runtime_tables_owning u bs tx msg fence first owns.

Theorem account_entries_supply_rows {F}(en:state 64 F):
code en=guest_table ->account_mark_registration en ->external_setter_rows en (fun x=>x<>gas_load(strlit "ts")40).
Proof.
intros C Rows site s x key val b ls rt V Here Fw S R Enter Pair NotStorage NotWarm NotCode.
destruct(remaining_setter_argument en s site _ C V Here Fw S R)as(y & k & v & [= <- <- <-] & Cases).
assert(Handles:x=gas_load(strlit "bs")72 \/x=gas_load(strlit "ts")8).
{ destruct Cases as[->|[->|[A|[A|[A|[A|A]]]]]];try tauto;
destruct site;try contradiction;destruct Here as[-> ->];discriminate Pair. }
assert(Mark:account_mark site=true)by(destruct Handles as[->| ->];destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(account_mark_entry en s site C V Mark)as(g & Member & At).
destruct(Rows g s Member At)as(bs & tx & msg & fence & first & owns & Tables).
pose proof Tables as(hp & os & fs & ws & H & A & Cap & _).
assert(T:runtime_tables_owning (set_locals ls(dec_clock s)) bs tx msg fence first owns).
{ apply(reserved_tables_across_older_frame s (set_locals ls(dec_clock s)) bs tx msg fence first hp hp owns Tables H H A ltac:(lia));reflexivity. }
destruct Handles as[->| ->];exists bs,tx,msg,fence,first,owns;split;[exact T|discriminate|exact T|discriminate].
Qed.
End Qz1ed7.

Module Qz1ed8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz876 Qz1d4e Qz1d52 Qz1e4d Qz1e4a Qzab0 Qz19cc Qz32a Qz318 Qze1 Qz81 Qz5 Qz3 Qz1218 Qz1010.

Import Qz1e4e Qz1d98 Qz1d95.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>warm_operand a|_=>false end.
Example warm_gate_checks:
forallb(cut_entry authorization_gate warm_body_mark prefix_name)(functions guestAst)=true /\
before_cut authorization_gate warm_body_mark prefix_name deleg_body=true /\
before_cut authorization_gate warm_body_mark prefix_name(function_body guestFn_warm_address)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem delegation_warm_after_gate {F}(en e:state 64 F):
code en=guest_table ->reached deleg_body en(function_body guestFn_warm_address)e ->
exists gate,lreach deleg_body en after_set_for gate /\reached after_set_for gate(function_body guestFn_warm_address)e.
Proof.
intros C At;destruct warm_gate_checks as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad At)as(q & gate & On & Pre & Post).
destruct reader_gate_checks as(_ & _ & _ & _ & Lex & Unique).
pose proof(marked_delegation_lexical authorization_gate en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter authorization_gate(subs deleg_body)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End Qz1ed8.

Module Qz1ed9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e4e Qz1e9c Qz1e99 Qz1e4c Qz1e2f Qz1ed7 Qz1ed5 Qz1d52 Qzab0 Qz1e4d Qz1e4a Qz1e9b Qzd65 Qzdef Qz8b7 Qzf0d Qz1e Qze1 Qz81 Qz1010 Qz1218 Qz3 Qz5 Qz1 Qz101e Qz8f2 Qz31e.
Open Scope N_scope.

Import Qz150a Qz4f Qz1da Qzd4 Qz1ed8 Qz1d98 Qze11 Qzed2 Qz1d68 Qz1542 Qzd65 Qzc08 Qze98 Qzd62 Qzc0c Qz184 Qzd60 Qz19d2 Qz670 Qz159 Qzc09 Qz1d1d Qz1d1c Qz16af Qze97 Qz8b1 Qz6a5 Qz31e Qze3 Qz18 Qzd5b.

Lemma catalog_warm_row {F}(e:state 64 F)bs tx msg fence first owns child:
runtime_tables_owning e bs tx msg fence first owns ->message_warm_handle e child msg ->
exists hp row,heap_ptr_at e hp /\w2n hp<=w2n heap_limit /\active_child e child /\gas_cell e child 168=Word(table_address row) /\
reusable_instance_ready e hp row /\apart_from owns row.
Proof.
intros Cat(tab & Ev & Slot & Cell).
pose proof Cat as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ _ Warm ltac:(left;reflexivity))as(pre & item & post & Eq & ((Dom & Field) & _)).
change(gas_cell e msg 152=Word(table_address item))in Field;rewrite Cell in Field;injection Field as Id.
assert(Member:runtime_catalog_slot e bs tx msg tab).
{ exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(conj Dom Cell)]]. }
destruct(catalog_slot_row e bs tx msg fence first owns tab Cat Member)as(hp & row & H & Max & <- & Ready & Apart).
exists hp,row;auto 8.
Qed.
End Qz1ed9.

Module Qz1eda.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd41 Qz44f.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze3 Qze1.
Import Qz107e Qz114b Qz114a Qz118d Qz1180.
Import Qz3 Qzd57 Qzd52 Qzdcd Qz18 Qz2ac Qzf19 Qz54 Qzdd3 Qz5.

Import Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qz111f Qz6a5 Qz6a4 Qz8c5 Qzc0c Qzd60 Qz159 Qz378 Qz670 Qz184 Qz153 Qzd4 Qz1 Qz4f Qz1102 Qz1104 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c Qz1321.
Import Qz15c5 Qz6a6.
Import Qz8c Qz4a Qzc09.
Import Qz170b Qz1780.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz31e Qz1010 Qz1d6e Qz8d6 Qz473 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz662 Qz1840 Qz1e Qz17c ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158 Qz81 Qzc06 Qz67 Qz1e2d.
Import Qz17e4 Qz1785.
Import Qz6a8 Qz6aa Qzed2 Qze99 Qz17e2.

Import Qzd5b Qzc08.
Import Qze96 Qze97 Qzd66.
Import Qz1e48 Qz1e47 Qz1e31 Qz1e3b Qzf0d Qzd65 Qz1e2f Qzebc Qz1783 Qz170e Qz10e4.
Import Qz1e4c Qz1ed9 Qze11.
Open Scope N_scope.

Lemma warm_heap_unique {F}(s:state 64 F)(a b:word 64):heap_ptr_at s a ->heap_ptr_at s b ->a=b.
Proof. unfold heap_ptr_at;intros A B;rewrite A in B;injection B as E;exact E. Qed.





(* Layout and scan across one warm_address call: built at the inner setter exit z over X plus the moved row, then moved to t. *)
End Qz1eda.

Module Qz1edb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd41 Qz44f.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze1.
Import Qz107e Qz114b Qz118d Qz1180.
Import Qzd65 Qzd57 Qzd52 Qzdcd Qz2ac Qzf19 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qze97 Qzf0d Qz8c5 Qzc0c Qzd60 Qze96 Qz153 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c Qz1321.
Import Qz15c5 Qz6a6.
Import Qzc09.
Import Qz1783.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz31e Qz1010 Qz1d6e Qz8d6 Qz473 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz662 Qz1840 Qz1e ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158 Qzc06.
Import Qz1e47 Qz17e4.
Import Qz6a8 Qz6aa Qzed2 Qz17e2.

Import Qzd5b Qzc08.
Import Qz5 Qz3 Qz1 Qz4d Qz51 Qz1d0 Qz68 Qzd1.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz9d Qzfd Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz81 Qz679 Qz54.
Import Qz631 Qz6a5 Qz6a4 Qz676 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz10fe Qze3.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz171d Qz1785 Qz170b Qz1780.
Import Qz1e48 Qz114a Qz1e2d Qz10e4 Qze99.
Open Scope N_scope.

(* The temporary band region over X: X pieces above lo below the old heap pointer, and single words inside X pieces. *)
Definition band_region(X:word 64->N->Prop)(lo:N)(hp:word 64)(b:word 64)(n:N):Prop:=
lo<=w2n b /\w2n b+n<=w2n hp /\(X b n \/(n=8 /\exists p k,X p k /\contained_word p k b)).

Lemma band_region_wide X lo hp b n:band_region X lo hp b n ->24<=n ->X b n.
Proof. intros(_ & _ & [Xb|(-> & _)])W;[exact Xb|lia]. Qed.

(* Directory pieces are at least 24 bytes: a band read cover projects back to X. *)
Lemma read_covered_scan_project {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X lo hp:
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(band_region X lo hp) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(band_region_wide X lo hp b len(DirCover b len P)).
exact(proj1(proj2(directory_piece_bounds t h0 dir parts records zones Dir b len P))).
Qed.

(* A lookup cell covered by a band word lies in the X piece containing that word. *)
Lemma covers_lookup_project {F}(t:state 64 F)bs tx msg owns X lo hp:
covers_runtime_lookup t bs tx msg owns(band_region X lo hp) ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b & len & (_ & _ & [Xb|(-> & p & k & Xp & Cp)]) & Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold contained_word in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.

(* Index segments are at least 24 bytes: a band index cover projects back to X. *)
Lemma index_cover_project {F}(t:state 64 F)top X lo hp:
named_builder_index_covered t top(band_region X lo hp) ->named_builder_index_covered t top X.
Proof.
intros C ix N R b len S;apply(band_region_wide X lo hp b len(C ix N R b len S)).
destruct(fresh_instance_is_reusable t top ix R)as(Bi & Wi & Si & Ri).
exact(proj1(proj2(reusable_table_contents_segments t top _ _ _ _ Ri Bi Si b len S))).
Qed.
End Qz1edb.

Module Qz1edc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cf Qz17cd Qz1783 Qz17b5 Qz11b8 Qz11b7 Qz11b3 Qz116d.
Import Qz17d0.
Import Qz6f5 Qz11be Qz107e Qz1051 Qz673.
Lemma reusable_segment_above_address {F}(s:state 64 F)hp r b n:
reusable_instance_ready s hp r ->instance_segments r b n ->w2n(table_address r)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & z & live & slots & Lay & _) Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem code_lookup_preserves_slab_storage_index {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp ix rv:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
(forall b n,instance_segments ix b n ->w2n dir<=w2n b /\ w2n b+n<=w2n buf) ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->
w2n buf<=w2n(load_table(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address ix)) /\ instance_ready t top ix /\
forall b n a,instance_segments ix b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros owns M Sk (Runtime & h & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Rest) P Named Ready Span Early Dbuf Btx ReadFloor Run.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr as <-.
set(spec:=Build_record_table 40 52 56 8).
destruct(row_binding_member s tx _ _ spec T ltac:(unfold spec;cbn;tauto))as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,instance_segments q p size ->segment_apart(block_key_address bs)52 p size).
{ intros p size S;pose proof(Apart _ 64 p size ltac:(apply Qzdef.active_key_region) S);unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx _ q rv M P A L Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot Row Safe Run)as((top & Hp & Al & Grow) & _ & Keep).
assert(Addr:load_table(memory s)tx 40=table_address q).
{ unfold load_table;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(table_address q))in V;now rewrite V. }
rewrite Addr in ReadFloor.
assert(Words:forall b n a,instance_segments ix b n ->contained_word b n a ->memory t a=memory s a).
{ intros b n a S C;destruct Ready as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b n S)as(Lo & Size & End).
destruct(Span b n S)as(Left & Right);apply(Keep b n a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(reusable_segment_above_address s hp q c k Row Src);left;lia. }
exists top;split;[exact Hp|split;[exact Al|split;[exact Grow|split;[|split;[|exact Words]]]]].
- rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(body,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named.
- destruct Ready as(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes ix)_ Live (proj1 Grow) Width eq_refl (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Words).
Qed.
End Qz1edc.

Module Qz1edd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd41 Qz44f.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze1.
Import Qz107e Qz114b Qz118d.
Import Qzd65 Qzd57 Qzd52 Qzdcd Qz2ac Qzf19 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qze97 Qzf0d Qz8c5 Qzc0c Qzd60 Qze96 Qz153 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c Qz1321.
Import Qz15c5 Qz6a6.
Import Qzc09.
Import Qz1783.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz31e Qz1010 Qz1d6e Qz8d6 Qz473 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz662 Qz1840 Qz1e ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158 Qzc06.
Import Qz1e47 Qz17e4.
Import Qz6a8 Qz6aa Qz17e2.

Import Qzd5b Qzc08.
Import Qz5 Qz3 Qz1 Qz4d Qz51 Qz1d0 Qz68 Qzd1.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz9d Qzfd Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz81 Qz679 Qz54.
Import Qz631 Qz6a5 Qz6a4 Qz676 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz10fe Qze3.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz171d Qz1785 Qz170b Qz1780.
Import Qz114a Qz1e2d Qz10e4 Qze99.
Import Qz1edb Qz1e48 Qz1eda Qz1180 Qz1edc Qzed2.
Open Scope N_scope.

(* registered_scan_index_owned_frame for a write band: only cells in [lo, old hp) need to be kept, given that every lookup cell,
   directory read piece and builder-index segment lies above lo. *)
Theorem registered_scan_band_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top:word 64)(owns X:word 64->N->Prop)(lo:N):
mapped s ->read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
index_message_separation s msg ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->named_builder_index_covered s hp X ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->lo<=w2n a /\w2n a+8<=w2n hp) ->
lo<=floor ->
lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\index_message_separation t msg /\
covers_runtime_lookup t bs tx msg owns X /\named_builder_index_covered t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->lo<=w2n b).
{ pose proof RC as(_ & h0 & parts & records & zones & old & fresh & index & H0 & _ & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _).
pose proof(warm_heap_unique s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(reusable_address_unique s hp hp index ix(fresh_instance_is_reusable s hp index Ready)(fresh_instance_is_reusable s hp ix R)Ea)as Ei;subst ix.
pose proof(reusable_segment_above_address s hp index b len(fresh_instance_is_reusable s hp index Ready)S);lia. }
set(Y:=band_region X lo hp).
assert(RCY:read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & Bl & Tl & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
pose proof(warm_heap_unique s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;split;[pose proof(catalog_read_piece_floor s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P);lia|split;[|left;exact(DirCover b len P)]].
exact(proj2(proj2(directory_piece_bounds s hp dir parts records zones Dir b len P))). }
assert(CovY:covers_runtime_lookup s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(warm_heap_unique s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b & len & Xb & Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(La & Ha).
exists a,8;split;[split;[exact La|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|].
unfold contained_word;lia. }
assert(IxY:named_builder_index_covered s hp Y).
{ intros ix Nm R b len S;split;[exact(IxL ix Nm R b len S)|split;[|left;exact(IxCov ix Nm R b len S)]].
destruct(fresh_instance_is_reusable s hp ix R)as(Bi & Wi & Si & Ri).
exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a(Lb & Hb & _)Ca;unfold contained_word in Ca;apply Band;lia. }
destruct(registered_scan_index_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y
M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt & Ixt & Covt & IxCt).
split;[exact(read_covered_scan_project t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X lo hp RCt)|split;[exact Ixt|split]].
- exact(covers_lookup_project t bs tx msg owns X lo hp Covt).
- exact(index_cover_project t top X lo hp IxCt).
Qed.
End Qz1edd.

Module Qz1ede.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz1393 Qzd41 Qz44f.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze1.
Import Qz107e Qz114b Qz118d.
Import Qzd57 Qzd52 Qzdcd Qz2ac Qzf19 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qze96 Qz153 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c.
Import Qz15c5 Qz6a6.
Import Qzc09.
Import Qz1783.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz31e Qz1010 Qz1d6e Qz8d6 Qz473 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz662 Qz1840 Qz1e ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158.
Import Qz1e47 Qz17e4.
Import Qzed2 Qz17e2.


Import Qz5 Qz3 Qz1 Qz4d Qz51 Qz1d0 Qz68 Qzd1.
Import Qz710 Qz95a Qz67 Qz18 Qzfd Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz81 Qz679 Qz54.
Import Qz631 Qz6a4 Qz676 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz10fe Qze3.
Import Qz1102 Qz10fb Qz10f6.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz171d Qz1785 Qz170b Qz1780.
Import Qz114a Qz1e2d Qz10e4.
Import Qz1edb Qz1e48 Qz1180.
Import Qzdef Qz8f2 Qz9d Qzc01.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qz670 Qzc08 Qze97 Qz6a5 Qz159 Qzc06 Qzd5b Qzd60 Qz8c5 Qz4f.
Import Qz1edd Qz165b Qz1321 Qze99 Qz1eda Qzf0d.
Open Scope N_scope.

(* Every lookup cell lies in [bs, hp): the records by the table layout, row segments by apartness from the owned withdrawal prefix. *)
Lemma lookup_cells_above_block {F}(s:state 64 F)(bs tx msg fence first hp:word 64)owns old fresh warm:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros RT Pre H G a At.
pose proof RT as(h & os & fs & ws & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & _).
pose proof(warm_heap_unique s h hp Ptr H)as E;subst h.
unfold lookup_layout_cell in At;destruct At as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold contained_word in C;try lia.
destruct(proj1 G r I)as(R & Ap).
pose proof(table_segment_above_prefix s hp r bs b len R Seg(Ap _ _ b len Pre Seg))as Lb.
destruct R as(Bi & Wi & Si & Ri).
destruct(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si b len Seg)as(_ & _ & Hb).
lia.
Qed.
End Qz1ede.

Module Qz1edf.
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
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Import Qz48e Qz48f Qz490.
Import Qz121e.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz31e Qzdca Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qz49.

Import Qz41b Qz416 Qz414.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380.
Import Qz152d Qz1528 Qz1387 Qze77 Qz382 Qz1384 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz1560 Qz155a Qz1558 Qz155c Qz1540.
Import Qz1382.


Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzef0.
Import Qz1665.
Import Qz156e Qz153e.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1666.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qze9a.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.

Import Qzddd.

Import Qz11ab Qzf0c Qz6f5 Qzde.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd41 Qz44f.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qz1390 Qz10e3 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qze3 Qze1 Qz184 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qz111f Qz118d Qz1180.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.
Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz171c.

Import Qz1785 Qz1783.
Import Qz165e Qz48f Qz48e Qz473.
Open Scope N_scope.

Example warm_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)(function_body guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma warm_avoids_error {F}:@avoids_evm_error F(function_body guestFn_warm_address).
Proof. exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 11)_ warm_cannot_raise_evm). Qed.
(* A finished warm_address call returns normally. *)
Lemma warm_finish_returns {F}(s t:state 64 F)o:code s=guest_table ->
evaluate(function_body guestFn_warm_address,s)=(o,t) ->finish_or_error o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros C E Fin;destruct o as[res|];cbn in Fin;[|contradiction].
destruct res;cbn in Fin;try contradiction.
all:lazymatch goal with
|E:evaluate(_,_)=(Some(panSem.Return ?w),_)|-_=>exists w;reflexivity
|E:evaluate(_,_)=(Some(Exception ?g ?x),_)|-_=>subst g;destruct(warm_avoids_error s t x C E)
end.
Qed.
End Qz1edf.

Module Qz1ee0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd41 Qz44f.
Import Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qz1144 Qzd5a Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze3 Qze1.
Import Qz107e Qz114b Qz114a Qz118d Qz1180.
Import Qzd57 Qzd52 Qzdcd Qz2ac Qzf19 Qz54 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qz111f Qz6a5 Qz6a4 Qz8c5 Qzc0c Qz159 Qz378 Qz184 Qz153 Qz4f Qz1102 Qz1104 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qz171c Qz1321.
Import Qz15c5 Qz6a6.
Import Qzc09.
Import Qz170b Qz1780.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz1010 Qz1d6e Qz8d6 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz1840 Qz1e Qz17c ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158 Qz81 Qz1e2d.
Import Qz17e4 Qz1785.
Import Qz6aa Qzed2 Qze99 Qz17e2.

Import Qzd5b Qzc08.
Import Qze96 Qzd66.
Import Qz1e48 Qz1e31 Qzf0d Qz1e2f Qzebc Qz1783 Qz170e Qz10e4.

Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import Qz39 Qz3a.
Import Qz1edf Qz1e3b Qz1e32 Qz4a Qz1e4c Qz1ed9 Qze11 Qz473.
Import Qze19 Qzd65.
Import Qzc06 Qz663 Qzc07 Qz662.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qzef6 Qzde.
Import Qz1eda Qz1e47 Qze97 Qzf0c Qz1345 Qz6f5.
Open Scope N_scope.

Lemma warm_msg_first_row_bytes {F}(s:state 64 F)(msg:word 64) wl:
List.Forall2(represents_block_row s msg)Qzd65.message_access_rows wl ->
exists w1,List.In w1 wl /\gas_cell s msg 152=Word(table_address w1) /\table_bytes w1=20.
Proof.
intros W;unfold Qzd65.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|split;[exact(proj2(proj1 R1))|exact(proj1(proj2 R1))]].
Qed.

(* The warm slot child+168 holds a word: warm_address loads it as htab_set's table argument. *)
Lemma warm_slot_word {F}(s t:state 64 F)(child:word 64)ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists tab,gas_cell s child 168=Word tab.
Proof.
intros M Ev Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & _ & Etab & _).
exists tab;exact(load_glob_w s _ child 168 tab Ev Etab).
Qed.

(* The actual warm row at a warm_address call inside the preparation links. *)
Lemma warm_row_at_call {F}(s t:state 64 F)(child:word 64)ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
prep_links s bs pl rows n bo arr tx log builder msg fence first child ->
exists r,gas_cell s msg 152=Word(table_address r) /\gas_cell s child 168=Word(table_address r) /\table_bytes r<=24 /\
forall hp,heap_ptr_at s hp ->truncate_row s hp r.
Proof.
intros M Ev Run(RM & (L168 & _) & W152 & _).
destruct(warm_slot_word s t child ret M Ev Run)as(tab & Wt).
destruct W152 as(h1 & r & G152 & Tr1).
assert(Et:tab=table_address r).
{ unfold load_table in L168;unfold gas_cell in Wt,G152;rewrite Wt,G152 in L168;exact L168. }
subst tab.
destruct RM as(h0 & old & fresh & warm & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wl & G & _ & _).
destruct(warm_msg_first_row_bytes s msg warm Wl)as(w1 & Iw & Ew1 & Bw).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:table_address w1=table_address r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(reusable_address_unique s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|split;[exact Wt|split]].
- rewrite Bw;lia.
- intros hp H;pose proof(warm_heap_unique s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
End Qz1ee0.

Module Qz1ee1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd41 Qz44f.
Import Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qz1144 Qzd5a Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze3 Qze1.
Import Qz107e Qz114b Qz114a Qz118d Qz1180.
Import Qzd57 Qzd52 Qzdcd Qz2ac Qzf19 Qz54 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qz111f Qz6a5 Qz6a4 Qz8c5 Qzc0c Qz159 Qz378 Qz184 Qz153 Qz4f Qz1102 Qz1104 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qz171c Qz1321.
Import Qz15c5 Qz6a6.
Import Qzc09.
Import Qz170b Qz1780.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz1010 Qz1d6e Qz8d6 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz1840 Qz1e Qz17c ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158 Qz81 Qz1e2d.
Import Qz17e4 Qz1785.
Import Qz6aa Qzed2 Qze99 Qz17e2.

Import Qzd5b Qzc08.
Import Qze96 Qzd66.
Import Qz1e48 Qz1e31 Qzf0d Qz1e2f Qzebc Qz1783 Qz170e Qz10e4.

Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import Qz39 Qz3a.
Import Qz1e3b Qz1e32 Qz4a Qz1e4c Qz1ed9 Qze11 Qz473.
Import Qze19 Qzd65.
Import Qzc06 Qz663 Qzc07 Qz662.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qzef6 Qzde.
Import Qz1eda Qz1e47 Qze97 Qzf0c Qz1345 Qz6f5.
Import Qz1ee0 Qz1edf.
Open Scope N_scope.

(* The key argument of warm_address is a word local. *)
Lemma warm_key_word {F}(s t:state 64 F)ret:
mapped s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,has_word s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & _).
exists kw;cbn[eval lookup_kvar]in Ek;unfold has_word;exact Ek.
Qed.

(* joint_warm_case with the warm row and slot produced from prep_links and the call itself. *)
End Qz1ee1.

Module Qz1ee2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.
Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz624 Qz1db7 Qz1dba Qz1d9a Qz1dae Qz1daf Qz1db0 Qz1db1 Qz1db3 Qz473 Qz12a6 Qz44f Qz44e Qz7c1 Qz3ae Qz608 Qz333 Qz5be Qz3ab Qze7f Qz1be0.
Import Qz1db5.
Import words.
Import lemmas.
Import asm.
Import Parameters.
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Import Qz13ae Qz3b8 Qz1259.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz32a Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Import Qz15de Qz15df.
Import Qz15d8 Qz15d9.
Import Qz1db8 Qz1db9 Qz15e0 Qz125e Qz1257 Qz15db Qz624 Qz625 Qz629 Qz124d Qz419 Qze7f Qz123d Qz165e Qz491 Qz48f.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz1218 Qz1 Qzd4.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.
Import Qz44d Qz608 Qz1e Qz453 Qz44f Qz23 Qz44e Qz41a Qz3ae Qz7c1.
Import Qz60c Qz1483 Qz1715 Qz55 Qz473 Qz477 Qz1dac Qz1dad Qz1d99 Qz1d9a Qze74 Qz17b.
Import Qz1dbb Qz1dba Qz1dae Qz1daf.
Open Scope N_scope.

(* One older cell kept across recovery_body, for any floor above the sponge frontier and the workspace. *)
Theorem recovery_cell_frame {F}(start en:state 64 F) cell ws:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->w2n ws+640<=w2n cell ->
(forall p z,reached recovery_body en p z ->FLOOKUP(globals z)workspace_key=Some(ValWord ws)) ->
forall out t,evaluate(recovery_body,en)=(out,t) ->launch_flow out ->memory t cell=memory en cell.
Proof.
intros M Base Full Floor Low WsLe Keep out t Run Good.
pose proof(path_code _ _(proj1 M)_ _ Full)as C.
eapply(recovery_older_cells start en cell M Base Full Floor Low).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+ exact(recovery_header_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+ destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
* exact(recovery_bytes_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
* destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(recovery_nonce_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++ exact(recovery_scalar_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++ assert(Id:f=strlit "secp256k1_recover").
{ unfold recovery_pending in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;exact(recovery_curve_older_word start en pre fin q args body loc ret rr cell ws M Full Floor WsLe Keep Lex Call Entry Eval Flow).
- exact Run.
- exact Good.
Qed.
End Qz1ee2.

Module Qz1ee3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qze97 Qzd65 Qzf0c Qz6f5 Qz670 Qzf0d Qzc08 Qz8c5 Qz6a5 Qzd4 Qzc06 Qze99 Qzd5e Qzd5d Qzd62.
Open Scope N_scope.
Theorem linked_warm_tables_above_block {F}(s:state 64 F)bs tx msg fence first owns child:
runtime_tables_owning s bs tx msg fence first owns ->owns (n2w 88)(w2n bs+80-88) ->child_message_links s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds) Low (Ac & St).
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
lazymatch type of Group with reusable_instance_group _ _ _ ?all=>assert(Bound:forall r,List.In r all ->w2n bs+80<=w2n(table_address r))end.
{ intros r Mem;destruct(proj1 Group r Mem)as((Base & _) & Apart).
specialize(Apart _ _ _ _ Low (or_introl(conj eq_refl eq_refl))).
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;assert(88<=sourceBase)by(vm_compute;discriminate);lia. }
intros off [->| ->];[rewrite Ac|rewrite St];unfold load_table;unfold gas_cell in Sa,Sb;[rewrite Sa|rewrite Sb];cbn[theWord];
apply Bound;apply in_or_app;right;cbn;auto.
Qed.
Corollary runtime_warm_tables_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros Tables Links;apply(linked_warm_tables_above_block s bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) child Tables);[|exact Links].
left;left;right;right;right;right;right;split;reflexivity.
Qed.
End Qz1ee3.

Module Qz1ee4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf31 Qze50 Qz4a Qz8b1 Qz54 Qze3 Qz4f Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.
Import Qz1d2b Qz1c6c Qz170e Qz16af Qz170b Qzf0d Qz1d2a Qz140e Qz670 Qz621 Qz870 Qzaa2 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz19d2 Qz107e Qz36e Qz2b5 Qz159 Qzc09 Qzc0c Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz1d2e Qz1d31 Qz1d33.
Import Qz9d Qz1659 Qzd62.
Import Base.
Import words.
Import Qzdf Qz42.
Import Qze0 Qz2ac Qz1bdf.
Import Qz383 Qz31e Qz17c ProtectedGlobal Qz382 Qzfc Qz4f5 Qz56 Qz1e Qz4f Qz67 Qz6e3 Qz197 Qz1 Qzd7f Qz54 Qz18 Qz23 Qze1.
Import Qz5 Qz3 Qz173 Qz2b5 Qz389 Qz1016 Qz679 Qz1c6 Qz159 Qz4a Qze3 Qz81 Qz2ef.
Import alignment.
Import Qz1d34 Qz1be0.
Open Scope N_scope.

Example recovery_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 8)recovery_body)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

(* recover_authority keeps the block, transaction, account-list and builder-index globals. *)
Lemma recovery_names_kept {F}(e t:state 64 F)o:
code e=guest_table ->evaluate(recovery_body,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)recovery_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 8)recovery_body Check e t o C Run).
Qed.

Import Qz6a8 Qz6aa.
Import Qzd5d Qz6a4 Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e.
Import Qzd61 Qzc0c Qzd64.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import panSem.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import Qz5 Qz3 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzc08 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz16fc.
Import Qz11ab Qzeed.
Import Qzd5d.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz6f5 Qzde Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b Qze97.
Import Qz167d Qz16b6 Qz16b5 Qz670 Qzc08 Qz159 Qz1321 Qze99 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz1393 Qzd41 Qz44f.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze1.
Import Qz107e Qz114b Qz118d.
Import Qzd57 Qzd52 Qzdcd Qz2ac Qzf19 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qz153 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c.
Import Qz6a6.
Import Qzc09.
Import Qz1783.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz31e Qz1010 Qz1d6e Qz8d6 Qz473 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz662 Qz1840 Qz1e ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158.
Import Qz1e47 Qz17e4.
Import Qz17e2.


Import Qz5 Qz3 Qz1 Qz4d Qz51 Qz1d0 Qz68 Qzd1.
Import Qz710 Qz95a Qz67 Qz18 Qzfd Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz81 Qz679 Qz54.
Import Qz631 Qz6a4 Qz676 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz10fe Qze3.
Import Qz1102 Qz10fb Qz10f6.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz171d Qz1785 Qz170b Qz1780.
Import Qz114a Qz1e2d Qz10e4.
Import Qz1edb Qz1e48 Qz1180.
Import Qzdef Qz8f2 Qz9d Qzc01.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qz670 Qzc08 Qze97 Qz159 Qzc06 Qzd5b Qzd60 Qz8c5 Qz4f.
Import Qz1edd Qz1321 Qze99 Qzf0d.
Import Qzed2 Qz6a5 Qze96.
Import Qz1e32 Qz1ede Qz15c5 Qz165b Qz1345 Qzebc Qz1eda.

(* The message runtime tables across a call that keeps only [bs, old hp). *)
Lemma runtime_message_band {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(hp stop:word 64):
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros RM H Ht A Sp Gb Gt D B Band.
change(runtime_tables_owning s bs tx msg fence first(message_table_regions bs pl rows n bo arr tx log builder fence first))in RM.
change(runtime_tables_owning t bs tx msg fence first(message_table_regions bs pl rows n bo arr tx log builder fence first)).
destruct(runtime_group_snapshot s bs tx msg fence first hp _ RM H)as(old & fresh & warm & Bl & Tl & Wl & G & Fr).
apply(Fr t stop Ht A Sp Gb Gt D B).
intros a C;destruct(lookup_cells_above_block s bs tx msg fence first hp _ old fresh warm RM
(message_prefix_region bs pl rows n bo arr tx log builder fence first)H G a C)as(Lo & Hi).
exact(Band a Lo Hi).
Qed.

(* Both warm links across a call that keeps only [bs, old hp). *)
Lemma warm_links_band_x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
warm_link_at t msg 152 /\warm_link_at t msg 160.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & W & G & Unique & Bounds)Ptr L1 L2 Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof(w2n_lt hp)as HL.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,gas_cell s msg off=Word(table_address r) ->(off=152 \/off=160) ->
warm_link_at s msg off ->warm_link_at t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready & Ap).
pose proof(conj Ready(warm_link_instance s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold gas_cell in *;rewrite Keep;[exact Sr| |];rewrite frame_slot_offset by(destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(truncate_row_segments s t hp r T Dom Byte).
intros b0 len cell Seg(C1 & C2);pose proof(row_segments_below s hp r b0 len T Seg)as Hb.
pose proof(table_segment_above_prefix s hp r bs b0 len Ready Seg
(Ap _ _ b0 len(message_prefix_region bs pl rows n bo arr tx log builder fence first)Seg))as Lb.
apply Keep;lia. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
End Qz1ee4.

Module Qz1ee5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz1393 Qzd41.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze1.
Import Qz107e Qz114b Qz118d.
Import Qzd57 Qzd52 Qzdcd Qz2ac Qzf19 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qze96 Qz153 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c.
Import Qz15c5 Qz6a6.

Import Qz1783.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d74 Qz1d1c Qz31e Qz1010 Qz1d6e Qz473 Qz2b5 Qz16 Qz17b Qz1840 ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5.
Import Qz1e47 Qz17e4.
Import Qzed2 Qz17e2.


Import Qz4d Qz51 Qz1d0 Qz68 Qzd1.
Import Qz710 Qz95a Qzfd Qz8f Qz40.
Import Qz103f.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz8c.
Import Qzfe7.
Import Qz631 Qz156.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fc.

Import Qz10fd Qz682.
Import Qz10fe Qze3.
Import Qz1102 Qz10fb Qz10f6.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz171d Qz1785 Qz170b Qz1780.
Import Qz114a Qz1e2d Qz10e4.
Import Qz1edb Qz1e48 Qz1180.
Import Qzdef Qz8f2 Qz9d.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qze97 Qzd60.
Import Qz165b Qz1321 Qze99 Qz1eda Qzf0d.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz515 Qz159 Qz4f Qz54 Qz1 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz54b.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import Qz17c Qz8d6.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import Qz16b Qz158 Qz672 Qz189 Qz184.
Import Qzc06.
Import Qzc07.
Import Qzc01 Qz6a5 Qz676.
Import Qzc08.
Import Qz1ede Qz1edd Qz1e2f Qzd5b Qzc09 Qz1d1d.
Open Scope N_scope.

(* The authorization layout across a call that keeps only the band [lo, old hp). *)
Theorem authorization_layout_band_frame {F}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s(fun _ _=>False) ->
index_message_separation s msg ->mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->lo<=w2n a /\w2n a+8<=w2n hp) ->
lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t(fun _ _=>False) /\
index_message_separation t msg.
Proof.
intros(h & a0 & b0 & X & H0 & A0 & Cap0 & Gr & Bound & Prefix & Cover & Dir & Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(warm_heap_unique s h hp H0 H)as E;subst h.
destruct(registered_scan_band_frame s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo
M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt & Ixt & Covt & IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(group_data_frame s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(instance_span s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb & Hb).
assert(Ra:w2n written<=w2n(table_address r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold contained_word in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L & Sz & En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End Qz1ee5.

Module Qz1ee6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1c3 Qz17c Qz318 Qz32a Qz3ad Qz6ad Qz876 Qz18 Qze1 Qz81 Qze3 Qz1e Qz6ac Qz600 Qz8e6 Qz159.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz1db5 Qz1d4b Qz1d4c Qz1e2f Qz1e4c Qz1e4b Qz1d1d Qz1d1c Qz1d52 Qz19d2 Qz1d91 Qzab0 Qz1e51 Qzdef Qzf0d Qzd52 Qzd54 Qz8f2 Qz31f Qzcca Qz1d56 Qz1010 Qzdf7 Qzd65 Qz670 Qzc08 Qz8b7.
Import Qz1e52 Qz101e.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz18.
Import Qze3 Qz4ff Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzc85 Qz1a9.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import Qz5 Qz3 Qz4f Qz18 Qz81 Qz16b8 Qz19a8 Qzefe Qz123d Qzfbb Qzd4 Qz1 Qz16fc.
Import Qz11ab Qzeed.
Import Qz6a8 Qz6aa.
Import Qz6a4.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd41 Qz44f.
Import Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qz1144 Qzd5a Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze3 Qze1.
Import Qz107e Qz114b Qz114a Qz118d Qz1180.
Import Qzd57 Qzd52 Qzdcd Qz2ac Qzf19 Qz54 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qz111f Qz6a5 Qz6a4 Qz8c5 Qzc0c Qz159 Qz378 Qz184 Qz153 Qz4f Qz1102 Qz1104 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qz171c Qz1321.
Import Qz15c5 Qz6a6.
Import Qzc09.
Import Qz170b Qz1780.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz1010 Qz1d6e Qz8d6 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz1840 Qz1e Qz17c ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158 Qz81 Qz1e2d.
Import Qz17e4 Qz1785.
Import Qz6aa Qzed2 Qze99 Qz17e2.

Import Qzd5b Qzc08.
Import Qze96 Qzd66.
Import Qz1e48 Qz1e31 Qzf0d Qz1e2f Qzebc Qz1783 Qz170e Qz10e4.

Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import Qz39 Qz3a.
Import Qz1e3b Qz1e32 Qz4a Qz1e4c Qz1ed9 Qze11 Qz473.
Import Qze19 Qzd65.
Import Qzc06 Qz663 Qzc07 Qz662.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qzef6 Qzde.
Import Qz1eda Qz1e47 Qze97 Qzf0c Qz1345 Qz6f5.
Import Qz1ee0 Qz1edf.

Import Qz1019.
Import Qz1d6e Qz144e Qz1d8d.
Import Qz1d8e Qz40 Qz1c Qz493 Qz2d2 Qz1262 Qz662.
Import Qz330 Qz1d94 Qz18b6 Qz1d93.
Import Qz150a.
Import Qzdf.
Import Qze0 Qz1bdf.
Import Qz383 ProtectedGlobal Qz382 Qzfc Qz6e3 Qzd7f.
Import Qz2b5 Qz1016 Qz679 Qz1c6.
Import Qz1ee1 Qz1ee0 Qz1d95 Qz17e4 Qz17e2.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz1270 Qz19cc Qz450.
Import Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qz1d54 Qz1d69 Qz19d2 Qzc09 Qz675.
Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz54 Qze50.
Import Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz2c8 Qz86f.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd5b.
Import Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1db7 Qz1db0 Qz1db1 Qz1db3 Qz5be.
Import Qz1db5.
Import Qz8f Qz197 Qz389 Qz2ef Qz7 Qz4f9 Qz15d0.
Import Qz13ae Qz3b8 Qz1259.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz32a Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Import Qz15de Qz15df.
Import Qz15d8 Qz15d9.
Import Qz1db8 Qz1db9 Qz15e0 Qz125e Qz1257 Qz15db Qz625 Qz629 Qz124d Qz419 Qze7f Qz123d Qz165e Qz491 Qz48f.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz1.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.
Import Qz44d Qz608 Qz1e Qz453 Qz44f Qz23 Qz44e Qz41a Qz3ae Qz7c1.
Import Qz60c Qz1483 Qz1715 Qz55 Qz473 Qz477 Qz1dac Qz1dad Qz1d99 Qz1d9a Qze74 Qz17b.
Import Qz1dbb Qz1dba Qz1dae Qz1daf.
Import Qze97 Qzd65 Qz670 Qzf0d Qzc08 Qz8c5 Qz6a5 Qzd4 Qzc06 Qzd5e Qzd5d Qzd62.
Import Qz1ee2 Qz1ee3 Qzf0c Qz6f5 Qzc85 Qz8f3 Qz8eb Qz624 Qz876 Qz1d56 Qz1d8f Qz1218 Qze99 Qz1eda.
Local Opaque before_cut.
Open Scope N_scope.

Example deleg_after_initialization:
before_cut tail_marker ProofBatch0085.Qz1d56.journal_entry_mark ProofBatch0085.Qz1d56.before_journal_name deleg_body=false.
Proof. Local Transparent before_cut. vm_compute;reflexivity. Qed.

(* The initialized attempt tail before any delegation entry: block pointer above the digit workspace and the sponge frontier, kept afterwards. *)
Theorem deleg_attempt_floors input ctxt s0 k(callD:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body callD ->
exists st(bs ws:word 64),reached Qz1e.entry_call start initialized_attempt_tail st /\reached initialized_attempt_tail st deleg_body callD /\
w2n ws+640<=w2n bs /\w2n sponge_frontier<=w2n bs /\
forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good deleg_after_initialization Root)as(q & st & Q & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(bs & ws & B & W & Room).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & _ & _ & (bs' & tab & B' & _ & Sp & _)).
rewrite B in B';injection B' as <-.
pose proof(path_code _ _ C _ _ Visit)as Cs.
exists st,bs,ws;split;[exact Visit|split;[exact From|split;[exact Room|split;[exact Sp|]]]].
intros p u R;split.
- rewrite(proj2(reached_keeps_key _ _(proj1 Qz8eb.block_pointer_after_init)_ st _ u Cs(proj2 Qz8eb.block_pointer_after_init)R));exact B.
- rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st _ u Cs eq_refl R));exact W.
Qed.

(* Recovery at the capture leaf keeps the header of the warm row. *)
Theorem capture_warm_header_keep {F}(start st s z:state 64 F)(bs ws:word 64) body1 ls1 rt1 rv
bsR pl rows n bo arr tx log builder msg fence first child:
mapped start ->base_addr start=n2w sourceBase ->
w2n ws+640<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)workspace_key=Some(ValWord ws)) ->
reached initialized_attempt_tail st capture_authority s ->reached Qz1e.entry_call start capture_authority s ->
prep_links s bsR pl rows n bo arr tx log builder msg fence first child ->
Qz81.entry_call s(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->
forall hp r0,heap_ptr_at s hp ->truncate_row s hp r0 ->gas_cell s msg 152=Word(table_address r0) ->unchanged_index_header s z(table_address r0).
Proof.
intros M Base Room Sp Keys Rs Rstart PL Enr Er hp r0 H Tr S0 c Cc.
pose proof(path_code _ _(proj1 M)_ _ Rstart)as Cs.
pose proof(entry_body _ _ _ _ _ _ Cs Enr)as Id;change(body1=recovery_body)in Id;subst body1.
assert(Rec:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(split;reflexivity).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rstart Rec Enr)as Re1.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rs Rec Enr)as Re1st.
destruct PL as(RM & Links & _).
pose proof RM as(h0 & _ & _ & _ & H0 & _ & Lim & _ & _ & _ & _ & _ & Gbs & _).
assert(Eb:bsR=bs).
{ pose proof(proj1(Keys _ _ Rs))as Kb;rewrite Gbs in Kb;injection Kb as E;exact E. }
subst bsR.
pose proof(runtime_warm_tables_above_block s bs pl rows n bo arr tx log builder msg fence first child RM Links 168(or_introl eq_refl))as Above.
assert(La:load_table(memory s)child 168=table_address r0).
{ rewrite(proj1 Links);unfold load_table;unfold gas_cell in S0;rewrite S0;reflexivity. }
rewrite La in Above.
pose proof(warm_heap_unique s hp h0 H H0)as E0;subst h0.
destruct(proj1 Tr)as(Bi & Wi & Si & Ri).
destruct(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si(table_address r0)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
destruct Cc as(Lo & Hi).
change(memory z c=memory(set_locals ls1(dec_clock s))c).
assert(Cl:w2n c+8<=w2n hp)by lia.
assert(Cs1:w2n sponge_frontier<=w2n c)by lia.
assert(Cw:w2n ws+640<=w2n c)by lia.
exact(recovery_cell_frame start(set_locals ls1(dec_clock s))c ws M Base Re1
(ex_intro _ hp(conj H(conj Cl Lim)))Cs1 Cw
(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Re1st R)))_ z Er I).
Qed.
End Qz1ee6.

Module Qz1ee7.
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
Import Qz31e Qz329 Qz6ad Qz45a Qzaac Qzcf0 Qzab6 Qz8e9 Qz4a Qz3b3 Qz9d Qz378 Qz62d.
Import Qzfde Qz1069 Qzfe5 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz5c0 Qz173.
Import Qz106a Qz1db6 Qz1db5 Qz1d1e Qze05 Qz8a9 Qz8f Qz64f Qzfe2 Qz64e Qz473.
Import Qz1d49 Qz1d9a Qz1dbb Qz7 Qz44f Qz44e Qz1d4d Qz1d4c Qz1be0 Qz1010 Qzab0 Qz1d52.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Import Qzcef Qz600 Qz3ac Qz333 Qz5bf.
Import alignment.
Import Qz31e Qzcf0 Qzab1 Qzfdc Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz4a Qz329 Qz378 Qz62d.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3.
Import Qzc5b Qz104d Qz106c Qz1064 Qz106a Qz18e0.
Import Qz1dbc Qz1d49.
Import Qzab2.
Import words alignment.
Import SourceSemantics Parameters.
Import Qzf31 Qze50 Qz4a Qz8b1 Qz54 Qze3 Qz4f Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.
Import Qz1d2b Qz1c6c Qz170e Qz16af Qz170b Qzf0d Qz1d2a Qz140e Qz670 Qz621 Qz870 Qzaa2 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz19d2 Qz107e Qz36e Qz2b5 Qz159 Qzc09 Qzc0c Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz1d2e Qz1d31 Qz1d33.
Import Qz9d Qz1659 Qzd62.
Import Base.
Import Qzdf Qz42.
Import Qz2ac Qz1bdf.
Import Qz383 Qzfc Qz4f5 Qz56 Qz67 Qz6e3 Qz197 Qzd7f Qz54 Qz23.
Import Qz2b5 Qz389 Qz1016 Qz679 Qz1c6 Qz2ef.
Import Qz1d34 Qz1be0.
Import Qz6a8 Qz6aa.
Import Qzd5d Qz6a4 Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e.
Import Qzd61 Qzc0c Qzd64.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import panSem.
Import Qz1d1d Qzd5b Qzc09 Qzc06 Qz19d2 Qz1d1c Qz6a4 Qz473 Qze05 Qz8a9 Qz318.
Import Qz5 Qz3 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzc08 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz16fc.
Import Qz11ab Qzeed.
Import Qzd5d.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz6f5 Qzde Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b Qze97.
Import Qz167d Qz16b6 Qz16b5 Qz670 Qzc08 Qz159 Qz1321 Qze99 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz1393 Qzd41 Qz44f.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze1.
Import Qz107e Qz114b Qz118d.
Import Qzd57 Qzd52 Qzdcd Qz2ac Qzf19 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qz153 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c.
Import Qz6a6.
Import Qzc09.
Import Qz1783.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz31e Qz1010 Qz1d6e Qz8d6 Qz473 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz662 Qz1840 Qz1e ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158.
Import Qz1e47 Qz17e4.
Import Qz17e2.


Import Qz5 Qz3 Qz1 Qz4d Qz51 Qz1d0 Qz68 Qzd1.
Import Qz710 Qz95a Qz67 Qz18 Qzfd Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz81 Qz679 Qz54.
Import Qz631 Qz6a4 Qz676 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz10fe Qze3.
Import Qz1102 Qz10fb Qz10f6.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz171d Qz1785 Qz170b Qz1780.
Import Qz114a Qz1e2d Qz10e4.
Import Qz1edb Qz1e48 Qz1180.
Import Qzdef Qz8f2 Qz9d Qzc01.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qz670 Qzc08 Qze97 Qz159 Qzc06 Qzd5b Qzd60 Qz8c5 Qz4f.
Import Qz1edd Qz1321 Qze99 Qzf0d.
Import Qzed2 Qz6a5 Qze96.
Import Qz1e32 Qz1ede Qz15c5 Qz165b Qz1345 Qzebc Qz1eda.
Import Qz1dbe Qz1ee4 Qz1d34 Qz1dbc.
Open Scope N_scope.

Example witness_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 14)witness_optional)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

(* ws_get_account_optional keeps the block, transaction, account-list and builder-index globals. *)
Lemma witness_names_kept {F}(e t:state 64 F)o:
code e=guest_table ->evaluate(witness_optional,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)witness_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 14)witness_optional Check e t o C Run).
Qed.
End Qz1ee7.

Module Qz1ee8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.

Import Qz332.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import Qz608 Qzab1 Qz329.
Import Qzab2 Qz698 Qz697 Qz414 Qz416 Qz378 Qz7 Qz491 Qz48e Qz48f Qz473.
Import list.
Import extra.
Import Qzab3 Qzcef Qz4a2 Qz382 Qz173 Qzd4 Qzab4 Qz479.
Import panSem panProps.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz1e Qze3 Qz18 Qz3b3 Qz382 Qz1 Qz9d Qz378 Qz62d.
Import Qz4f Qzcf1 Qz3de Qzbcc Qz5d5 Qz330 Qzbce Qzcfc Qz630 Qzab1.
Import Qzd0e Qzd03 Qzaa6 Qz479 Qzab4 Qz4a2 Qz1da Qz23 Qzd0f Qz621 Qz63 Qz4a Qz159 Qz450.
Import SourceSemantics.
Import Qzaa9 Qzaa6 Qzab4 Qz479 Qz17c Qz321 Qzd4 Qz473 Qzaa2 Qzd06 Qz491 Qz2ac.
Import Qz8d7 Qzd10 Qz5f7 Qz630.
Import Qz3 Qz5 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzbcc Qz5f9 Qz67 Qz159 Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Import Qzcef Qz600 Qz3ac Qz333 Qz5bf.
Import Qz1d1e Qz1064 Qzd03 Qzcf1 Qz3de Qz64f Qz378 Qz1060 Qz1061 Qzf7 Qzfe2.
Import Qz1dbc Qz63 Qzcfc Qzbcf Qzbce Qzfdb Qz31e Qz4f Qzab2 Qz2e9 Qzab1.
Import Qz81.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz150a Qz3e4 Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz170f Qz170e Qz16af Qz170b Qze45 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qz8b7 Qz1620 Qz140e Qz8af Qz899 Qze11 Qze04 Qze47 Qz36e Qze03 Qzd78 Qz321 Qz36d Qz1da Qz3b4 Qze50 Qz1c7 Qz1dc1 Qz2b5.
Import Qz1d30 Qz1d31 Qz1e10 Qzdc6.
Import Qz1e09.
Import Qz1e0f Qz1e13 Qz873 Qz1d2f Qz1e14 Qz1631 Qz10d5 Qz1e15 Qz1d47 Qz8b1 Qz1e16 Qze28 Qz1e17 Qz1d34 Qzaa2 Qz870 Qzaa4 Qzaa5.
Import Qz1e18 Qz1e20 Qz1e2b Qz1d48 Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz479 Qz1e1b Qz1e1a Qz1e19 Qz1e1d Qz1e24 Qzaa3 Qz1d32.
Import Qz1d6e Qz1d4f Qz1d4c Qzab0 Qze01 Qz477 Qz149.
Import Qz1e2c Qz1e30 Qz1d6f.
Import Qzcf7 Qz17b.
Import Qz1e2f.


Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz3b3 Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628.
Import Qz6ad Qz877 Qz330 Qz88f Qz7.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a6 Qz6a5 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53.
Import Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qz8c5 Qz5ad.
Import Qzd5c.
Import Qzd61.

Import Qzd66.
Import Qze98.
Import Qzddd.
Import Qz184 Qzd62.

Import Qze19.
Import Qz663 Qzc07 Qz662.
Import Qzd5e Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621.

Import Qz1d1d Qzd5b Qzc09 Qzc06 Qz19d2 Qz1d1c Qz6a4 Qz473 Qze05 Qz8a9.
Import Qz5 Qz3 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzc08 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz16fc.
Import Qz11ab Qzeed.
Import Qzd5d.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz6f5 Qzde Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz4a Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd65 Qzd62 Qzd5e Qzd5d.
Import Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qz184 Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b Qze97.
Import Qz167d Qz16b6 Qz16b5 Qz670 Qzc08 Qz159 Qz1321 Qze99 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz1393 Qzd41.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2.
Import Qz114b Qz118d.
Import Qzd57 Qzd52 Qzdcd Qzf19 Qzdd3.

Import Qz118c.
Import Qz1396 Qz15bb.
Import Qze98.




Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz17b5 Qz153 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c.
Import Qz6a6.


Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d74 Qz1d6e Qz16 Qz1840 Qz649 Qzcd5.
Import Qz17e4.
Import Qz17e2.


Import Qzd66.
Import Qz1e47 Qz1e31 Qz1e3b Qz1783.
Import Qz1e4c Qz1ed9 Qze11.
Import Qzf0c Qz6f5.
Import Qzf31 Qz8b1 Qz61a Qzaad Qz36d Qz618 Qz479 Qzab4 Qz4e8 Qz2ec Qz74 Qz149.
Import Qz1d2b Qz1c6c Qz170e Qz16af Qz1d2a Qz140e Qz621 Qz870 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz107e Qz36e Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz1d2e Qz1d31 Qz1d33.
Import Qz1659 Qzd62.
Import Qzdf.
Import Qze0 Qz1bdf.
Import Qz383 ProtectedGlobal Qz382 Qzfc Qz6e3 Qzd7f.
Import Qz2b5 Qz1016.
Import Qz1d34.
Import Qz4d Qz1d0 Qz68 Qzd1.
Import Qz710 Qz95a Qzfd Qz40.
Import Qz103f.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz8c.
Import Qzfe7.
Import Qz631 Qz156.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fc.

Import Qz10fd Qz682.
Import Qz10fe.
Import Qz1102 Qz10fb Qz10f6.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz171d Qz1785 Qz170b Qz1780.
Import Qz114a Qz1e2d Qz10e4.
Import Qz1edb Qz1e48 Qz1180.
Import Qzdef Qz8f2 Qz9d.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qze97 Qzd60.
Import Qz1321 Qze99 Qzf0d.
Import Qzed2 Qze96.
Import Qz1e32 Qz15c5 Qz165b Qz1345 Qz1eda.
Import Qz8c3 Qz515.
Import Qz64a Qz5ae Qz50e Qz5b7 Qz640 Qz63e.
Import Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz54b.
Import Qz679 Qz1c6 Qz384 Qz15a Qz5b0.
Import Qz8d6.
Import Qz3ba Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00.
Import Qzc02 Qzc04.
Import Qzc05 Qz693.
Import Qz16b Qz158 Qz672 Qz189 Qz184.

Import Qzc07.
Import Qzc01 Qz6a5 Qz676.

Import Qz1ede Qz1edd Qz1e2f.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz1270 Qz19cc Qz450.
Import Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.
Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz54 Qze50.
Import Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz2c8 Qz86f.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd5b.
Import Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1db7 Qz1db0 Qz1db1 Qz1db3 Qz5be.
Import Qz1db5.
Import Qz8f Qz197 Qz389 Qz2ef Qz7 Qz4f9 Qz15d0.
Import Qz13ae Qz3b8 Qz1259.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz32a Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Import Qz15de Qz15df.
Import Qz15d8 Qz15d9.
Import Qz1db8 Qz1db9 Qz15e0 Qz125e Qz1257 Qz15db Qz624 Qz625 Qz629 Qz124d Qz419 Qze7f Qz123d Qz165e Qz491 Qz48f.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz1218 Qz1 Qzd4.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.
Import Qz44d Qz608 Qz1e Qz453 Qz44f Qz23 Qz44e Qz41a Qz3ae Qz7c1.
Import Qz60c Qz1483 Qz1715 Qz55 Qz473 Qz477 Qz1dac Qz1dad Qz1d99 Qz1d9a Qze74 Qz17b.
Import Qz1dbb Qz1dba Qz1dae Qz1daf.

Import Qz1da4 Qze7f Qz1da8 Qz1dab Qz1da7 Qz38d Qz1da0 Qz1da2 Qz1bdc Qz1bc4 Qz1bc3 Qz1bd9.
Import Qzd5b Qz16b8 Qzfbb Qzebc Qz6a4.
Import Qzefe Qz64c Qz16fc Qz55 Qze98 Qze96.
Import Qz17cc Qzd60 Qzc0c Qz184 Qz1542 Qz48e Qz48f.
Import Qz2f2 Qz332 Qz31b Qz197 Qz44a Qz454 Qz1483.
Import Qz1646 Qz319 Qz2db Qz5be Qz7c1 Qz3ab.
Import Qz1c3 Qz6ad Qz6ac Qz600.
Import Qz1d4b Qz1e2f Qz1e4b Qz1d1d Qz1d1c Qz1d91 Qz1e51 Qzdef Qzd52 Qzd54 Qz450 Qz23 Qz8f2 Qzcca Qzdf7 Qz8b7.
Import Qz1e52.
Import Qzc84 Qz625 Qz8ec Qz8e6 Qz1c6.
Import Qz1a9.
Import Qza Qz1a Qz2e Qz2f Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import Qz39 Qz3a.
Import Qz1e3b Qz1e32 Qzde Qz1e4c Qz1ed9 Qze11.
Import Qz1e47 Qz1345.
Import Qz1edf.
Import Qz1019 Qz14b1 Qzc14 Qz1011 Qz101e.
Import Qz1d6e Qze0 Qz144e Qz1d8d Qz1715.
Import Qz1d8e Qz40 Qz1c Qz19d2 Qz493 Qz2d2 Qz1262 Qz2ac Qz54 Qz1bdf Qz662.
Import Qz1d94 Qz18b6 Qz1d93.
Import Qz150a Qz123d.
Import Qz1ee1 Qz1ee0 Qz1d95 Qz19a9 Qz17e4 Qz17e2.
Import Qze97 Qzd65 Qz670 Qzf0d Qzc08 Qz8c5 Qz6a5 Qzd4 Qzc06 Qzd5e Qzd5d Qzd62.
Import Qz1ee3 Qzc85 Qz8f3 Qz8eb Qz624 Qz1d56 Qz1d8f Qze99.
Import Qz1ee5 Qz1ede Qz1ee2 Qz1dac Qz1d73 Qz1956 Qzc09 Qz1218 Qz1eda Qzf0c Qz6f5 Qz1783.
Import Qzfde Qz1069 Qzfe5 ProtectedGlobal Qz5c0 Qz173.
Import Qz1db6 Qz1db5 Qze05 Qz8a9 Qz8f Qz64f Qzfe2 Qz64e Qz473.
Import Qz1d9a Qz1dbb Qz3ac Qz333 Qz1d4d Qz1d4c Qz1be0 Qz1010 Qzab0 Qz1d52.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz5ff.
Import Qz31e Qzcf0 Qzab1 Qzfdc Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz4a Qz329 Qz378 Qz62d.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz17c Qz3b3.
Import Qzc5b Qz104d Qz106c Qz1064 Qz106a Qz18e0.


Import Qz1ee4 Qz1d34.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Import Qz8e8 Qzab6.
Import Qzd13 Qz1ee6 Qzcc9.
Import Qz1dbe Qz1ee7 Qz1d1e Qz1dbc Qz1d49 Qzab2 Qz8e9.
Import Qzd12 Qz1dbd Qz630 Qzcfc.
Open Scope N_scope.

(* The decoder premise of the witness case at a direct witness_optional call: guest arenas at every decode call from the reached call. *)



Import Qz1d49 Qzab2 Qz1dbc.
(* The keccak scratch layout at every hash call reached inside a direct witness read. *)
Lemma witness_layout_direct {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start witness_optional en ->
forall v,reached(function_body guestFn_ws_get_account_optional)en account_hash v ->
keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B Re v P;exact(proj2(authorization_runtime_layout start v Qzab2.account_hash M B eq_refl(reached_trans _ _ _ _ _ _ Re P))).
Qed.
End Qz1ee8.

Module Qz1ee9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzbcc Qz459 Qz4f5 Qz1d1e Qz1c0f Qz1d14 Qz1d26 Qz3 Qz17c Qz318 Qz1c03 Qz138b Qz1383 Qz44f Qz3ac Qz333 Qzcfc Qz11ff Qzd13 Qzaac Qz18 Qz2ac Qz5d5 Qz5f7 Qz454 Qz1024 Qze1 Qz630 Qz31e Qz81 Qz8b8 Qz55 Qz12c5 Qze3 Qz5 Qz1010 Qz1e Qz8e Qz63 Qz4f Qz1dbf Qz1ee8 Qzcf1.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=is_call_to(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(excluded_entry leaf_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry leaf_site init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qz17c.entry_ok nibble_buffer gs_allow)(functions guestAst)=true /\
Qz17c.keeps_key nibble_buffer gs_allow witness_optional=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem world_account_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys witness_optional s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(witness_optional,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Arena:guest_arenas s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(paired_source_arena leaf_site start s witness_optional lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp & fp & top & (H & _) & _ & L & _).
destruct(initialized_system_nibble_order input ctxt s0 k sys witness_optional s D Sys Path)as(bs & nib & G & N & Below).
assert(Nib:forall p u,reached witness_optional s p u ->FLOOKUP(globals u)nibble_buffer=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_same)_ _ _ _ C (proj2 nibble_same)A));exact N. }
assert(Fl:pointer_property(above_floor 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n sponge_frontier<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n heap_limit<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n heap_limit).
{ destruct(sys_key_address input ctxt s0 k sys D Sys)as(b0 & Bg & All).
destruct(All _ _ Path)as(G' & _);rewrite G in G';injection G' as <-.
rewrite Base in Bg;injection Bg as <-;exact BsBound. }
refine(witness_high_cell_frame s t a nib _ 0 C ltac:(lia) ltac:(lia) Top Nib Fl
(witness_layout_direct start s M B Root) _ Run Logic.I).
refine(witness_decoder_high start s a sp M B (installed_root_constants input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(reached_exit_clock _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(paired_source_arena decode_site start u decode_call lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem storage_root_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_ws_storage_root_of)s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[function_body guestFn_ws_storage_root_of body]in Run.
destruct(lexical_binding_return _ s s t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z & last & En & Body & L & Post & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(witness_optional,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys witness_optional(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_ =>
pose proof(read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity)
y last _ (lreach_code _ _ _ _ C L) Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(world_account_high input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Definition storage_trie_frames {F}(x:state 64 F) sp lower floor:=
forall site y args b ls rt z v,
lreach world_body x site y ->calls_here site(strlit "ws_storage_trie")args ->
Qz81.entry_call y(strlit "ws_storage_trie")args b ls rt ->
scratch_value sp(globals y) ->lower<=clock z ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.

Theorem world_state_reads_from_trie input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys world_body x ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals x) ->lower<=clock t ->
evaluate(world_body,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
storage_trie_frames x sp lower floor ->world_state_reads x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(storage_cursor_at x y world_body sp site Mx Ptr (proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(reached_return_time _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K (N.le_trans _ _ _ Time T) Body)].
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (lreach_code _ _ _ _ (proj1 Mx)At) En Fn)as ->.
intros a A;exact(storage_root_high input ctxt s0 k sys _ z sp lower val base D M B Sys
(reached_trans _ _ _ _ _ _ Path Call) U P Base Limit K (N.le_trans _ _ _ Time T) Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End Qz1ee9.

Module Qz1eea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz459 Qz1d14 Qz1d17 Qz3 Qz318 Qz11ff Qz18 Qz2ac Qz5d5 Qz5f7 Qz454 Qz1024 Qz81 Qze3 Qz5 Qz1010 Qz1e Qz1073 Qz1d13 Qz159 Qz63 Qzc0d Qz12c5 Qz1ee9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.

Definition sload_writers {F}(h:state 64 F)(rec:word 64)lower:=
forall x z v sp,reached(function_body guestFn_op_sload)h world_body x ->
scratch_value sp(globals x) ->w2n sp<=w2n rec ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
storage_trie_frames x sp lower (w2n rec).

Example trie_entry_excluded:
forallb(excluded_entry cache_entry_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry cache_entry_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition cache_at_sload {F}(h:state 64 F) lower:=
forall en z v,reached(function_body guestFn_op_sload)h cache_body en ->
evaluate(cache_body,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
exists hp ws item,heap_ptr_at en hp /\sourceBase<=w2n ws /\witness_storage_cache en hp ws item.

Theorem sload_writers_from_cache {F}(start h:state 64 F) rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(function_body guestFn_op_sload)h ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
cache_at_sload h lower ->sload_writers h rec lower.
Proof.
intros M Base H U P Cache x t r sp At Ptr Bound Run Time site y args b ls rt z v L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 My) En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(Cache e z v Call Body T)as(hp & ws & item & Heap & Low & Ready).
assert(A:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:heap_ptr_at e h0)by exact(proj1 Pt).
unfold heap_ptr_at in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a High;exact(storage_trie_high e z hp fp sp ws item v (path_mapped _ _ _ _ M Path)
Pt O Low Ready Body a (N.le_trans _ _ _ Bound High)).
Qed.
End Qz1eea.

Module Qz1eeb.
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
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382.
Import Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Import Qzcef Qz8d7 Qz600 Qz3b1 Qz3ac Qz333 Qz5bf Qz87 Qz4d Qz4e Qz2ef.
Import Qz334 Qz76 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337 Qz369 Qz7e.
Import Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f Qz365 Qz8f Qz175 Qzd0.
Import Qzdf Qz393 Qz42 Qz64 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz8c.
Import Qz50 Qzde Qz9d Qz395 Qz396 Qz82 Qz1c Qz7 Qz26 Qz1c5 Qz398.
Import Qz38b Qz55 Qz30a Qz68 Qz4a Qzc3 Qz399 Qz79 Qz39a Qz39c Qz39b.
Import Qz39d Qz39e Qz39f Qz3a0 Qz3a1 Qz3a2 Qz3a3 Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63 Qz3ec.
Import Qz443 Qz446 Qz447 Qz448 Qz449 Qz411 Qz440 Qz44a Qz44f Qz44e Qz41a.
Import Qz44d Qz44b Qz453 Qz23 Qz450 Qz2db Qz2f0 Qz2f1 Qz332 Qz31e Qz31b Qz2f2.
Import Qz319 Qz455 Qz454 Qz17a Qz17b Qz17c Qz31a Qz31c Qz31d Qz601 Qz602 Qz607.
Import Qz5be Qz606 Qz5bc Qz608 Qz609 Qz621 Qz623 Qzab1 Qz329 Qz698 Qz697 Qz414.
Import Qz416 Qz378 Qz491 Qz48e Qz48f Qz473 Qzab3 Qz4a2 Qz173 Qzd4 Qzab4 Qz479.
Import Qz6ad Qz45a Qzaac Qzcf0 Qzab6 Qz8e9 Qz3b3 Qz62d Qzcf1 Qz3de Qzd03 Qz5d5.
Import Qzbce Qzcfc Qz630 Qzd0e Qzaa6 Qz1da Qzd0f Qzaa9.
Import Qz321 Qzaa2 Qzd06 Qz2ac Qz5f7 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz54 Qz184.
Import Qz670 Qz672 Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz189 Qz640 Qz63e Qz5ad Qz16b.
Import Qz158 Qz873 Qz874 Qz5b2 Qz5b6 Qz5b0 Qz54b Qz679 Qz1c6 Qz384 Qz15a.
Import Qz8d5 Qz662 Qz8d6 Qz3ba Qz3b8 Qz8cc Qz8d8 Qz3b7 Qz8c5 Qz616 Qz56.
Import Qz4f5 Qz8dd Qz60c Qz61c Qz625 Qz626 Qz456 Qz6aa Qzef Qz6ab Qzaab.
Import Qz870 Qz6ac Qzced Qzac9 Qz8e6 Qzaa7 Qze2e Qz11ce Qz11c8 Qzc0d Qz889.
Import Qzc54 Qz3ab Qz8ea Qz927 Qzc3e Qze30 Qz17e9 Qzd5d Qzdf6 Qzd65 Qz8b8 Qz957.
Import Qzaff Qzb00 Qzaea Qz5c0 Qz317 Qz5fa Qz628 Qz877 Qz88f Qz4ff Qz890 Qz8b9.
Import Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qzf7 Qz8d4 Qz6a6 Qz8cb Qz8de Qz8ec Qz8eb.
Import Qz8f3 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59.
Import Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52 Qzc09 Qzd5b Qzc06 Qz663 Qzc07.
Import Qzd5e Qzd5f Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz197 Qzcee Qzd14 Qzd13.
Import Qzddb Qzd66 Qze99 Qze97 Qz1055 Qzeed Qzebc Qzef0 Qz1056 Qz1078 Qz1077 Qz1076.
Import Qz1067 Qzcdb Qz1079 Qzf83 Qz107d Qz106e Qz106d Qz1072 Qz1074 Qz1073 Qz1075.
Import Qzfe2 Qz64f Qz629 Qz649 Qzefe Qz0 Qz632 Qz154 Qz74 Qz150.
Import Qz1c7 Qz62f Qz631 Qz645 Qz646 Qz647 Qz648 Qz5af Qz64b Qz64c.
Import Qz5b9 Qz64d Qz653 Qz652 Qz654 Qz659 Qz65a Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qz675.
Import Qz8bf Qz690 Qz66e Qz671 Qz8c0 Qz693.
Import Qzcb4 Qz385 Qz5ba Qz9f Qzcb5 Qzcb6 Qz6a3 Qz5ac.
Import Qz102e Qz103a Qz10bf Qz107e Qz10e1 Qze96 Qze98 Qz10ee Qz1154 Qze7 Qz156 Qz88a.
Import Qz103d Qzf0 Qz73 Qz103e Qz14b Qz1045 Qz1046 Qz1d0 Qz710 Qz1044 Qz1048 Qzbfc.
Import Qz1049 Qza1 Qze8d Qz104a Qz471 Qz104b Qz1051 Qz488 Qz107a Qz1052 Qz10e6.
Import Qz10d0 Qz1152 Qz651 Qz1153 Qz10e7 Qz107f Qz107b Qz682 Qzdc9 Qz1080 Qzcd8 Qzed5.
Import Qzeef Qz3ae Qz5bd Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz41 Qz5e Qz16 Qz10.
Import Qzd1 Qz95a Qzfd Qz103f Qz1040 Qz1041 Qzfe9 Qz10f4 Qz105e Qz10f5 Qzfe7 Qz10f6.
Import Qz10f7 Qz10f8 Qz10fb Qz10fc Qz10ff Qz70 Qz75 Qz8e Qz62 Qz90.
Import Qz6b Qz47 Qz94 Qz8b Qz60 Qz3e Qz48 Qz95 Qz96 Qz99 Qz6a Qz69.
Import Qz9a Qz9b Qz5c Qz5f Qz20 Qz9c Qz7ed Qz64e Qz650 Qz655 Qz67a Qz656.
Import Qz67b Qz657 Qz67c Qz67d Qz14a Qz67e Qz627 Qz56f Qz67f Qz152 Qz591.
Import Qz680 Qz681 Qzbfe Qzbff Qzbfd Qzc00 Qzc01 Qzc02 Qzc04 Qzc05.
Import Qzed2 Qz10e4 Qz11bd Qz157 Qz169 Qz167 Qz80 Qz12f Qz16a Qz86 Qz155 Qz9e.
Import Qz16c Qz16d Qz17e Qz183 Qz186 Qz187 Qz188 Qz500 Qz501 Qz166 Qz509.
Import Qz507 Qz165 Qz50d Qz50c Qz164 Qz514 Qz163 Qz51c Qz505 Qze9d Qze94 Qze95.
Import Qze9e Qze9f Qz582 Qzea2 Qzdf2 Qzd84 Qz52c Qz54d Qzea3 Qzea4 Qzea5.
Import Qzea7 Qz52d Qz2f5 Qze9a Qzead Qzeae Qzeb5 Qzeb2 Qzea8 Qzeb6 Qzeb7 Qzeb8.
Import Qzeb3 Qzebd Qzee5 Qzee1 Qzee4 Qzee9 Qzec2 Qzed4 Qzcd5 Qze9c.
Import Qzef9 Qzefd Qzefa Qz8c2 Qz8c4 Qz19 Qz14c Qzf4.
Import Qz14d Qz160 Qz14f Qzf Qz161 Qz162 Qz516 Qz520 Qz6e7 Qz6ee Qz6ed.
Import Qz6e8 Qz6ef Qz6f0 Qz6f1 Qz6f3 Qz51d Qz6f2.
Import Qz519 Qz861 Qz6f5 Qz862 Qz863 Qz869 Qzd82 Qz866 Qz6f4 Qzd83 Qzd85.
Import Qzd86 Qzd87 Qz864 Qz867 Qzd89 Qzd88 Qzdaf Qz577 Qz572 Qzea9 Qzeab Qzeac.
Import Qzd9b Qzd97 Qzd91 Qzd8a Qzd8d Qzeaf Qz85d Qzeb0 Qzeb1 Qzebb Qzfda Qz323.
Import Qz2e0 Qzc5e Qz459 Qz104c Qzc5b Qzc5a Qz104d Qzcae Qz104f Qz1050 Qz11be Qz11c0.
Import Qz11c2 Qz11c4 Qz11c1 Qz11c5 Qz884 Qz6a2 Qz2da Qz2dc Qz2dd Qz2de Qz2f3.
Import Qz313 Qz314 Qz315 Qz35 Qz324 Qz325 Qz11cd Qzc76 Qze50 Qzc72 Qzc3f Qze2f.
Import Qz11d0 Qz1d13 Qzc3d Qzbcb Qz11c3 Qzb04 Qz1187.
Import Qz1c4 Qz112f Qz1198 Qz119b Qz119c Qz119d Qz119e Qz68b Qzf13 Qz11a8 Qz11a9 Qz11aa.
Import Qz683 Qz1199 Qz112a Qz110e Qz68f Qz5a4 Qz119a Qz10f9 Qz115e.
Import Qz11ab Qzfbb Qz11ac Qz11ad Qz11ae Qz11b0 Qz502 Qz503.
Import Qz52f Qz530 Qz536 Qz53c Qz54a Qz52e Qz84 Qzcb Qz5a1 Qz512 Qz528.
Import Qz531 Qz54c Qz54e Qz54f Qz550 Qz55f Qz554 Qz556 Qz558 Qz559.
Import Qz592 Qz588 Qz596 Qz56c Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0.
Import Qz59f Qzed8 Qzec3 Qzebf Qzeda Qz5a2 Qzedb Qz513 Qz552.
Import Qzed9 Qzedc Qzec7 Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6.
Import Qzede Qzedf Qzee0 Qz573 Qz182 Qz32.
Import Qz53d Qz18a Qz2d Qzee2 Qz11af Qz11a7 Qz58a Qz17f Qz18c Qz590.
Import Qz524 Qz11a6 Qzee3 Qz11a3 Qz11a1 Qz11a2 Qz11b1 Qz691 Qz692.
Import Qz677 Qz11b2 Qz11b3 Qz678 Qz68e Qz65b Qz11b4 Qz10fa Qz10fe Qz62a Qz6af.
Import Qz2be Qz2b6 Qz11b5 Qz11b6 Qz1100 Qz1101 Qz3b5 Qz12b Qz11b7.
Import Qz380 Qz381 Qz3af Qz3b0 Qz320 Qz3b2 Qz2c2 Qz3b4 Qz49 Qz4c Qz11b8 Qz11b9.
Import Qz6fe Qz1094 Qz11ba Qz4b7 Qz11bb Qz11bc Qz11bf Qz11d2 Qz11d1 Qz11d3 Qz11d4.
Import Qz11d5 Qz11d7 Qz11d6 Qz1093 Qz11d8 Qz11d9 Qz11da.
Import Qz11db.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cache_free_names:=Eval vm_compute in grow_preparation 18
(List.map strlit["ws_storage_root_of";"memeq";"htab_get";"decode_witness_to_mpt";"htab_set";"heap_mark";"alloc";
"keccak256";"trie_lookup";"heap_release";"rlp_decode_fully";"u256_from_be"]).
Definition cache_free_member f:=existsb(fun k=>bool_decide(f=k))cache_free_names.
Example cache_free_checked:
forallb(excluded_entry cache_entry_mark cache_free_member)(functions guestAst)=true /\cache_entry_mark cache_body=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Code whose calls stay inside the closure above never enters ws_storage_trie. *)
Lemma no_cache_reach {F}p(s u:state 64 F):
code s=guest_table ->excludes_site cache_entry_mark cache_free_member p=true ->reached p s cache_body u ->False.
Proof.
intros C X R;pose proof(excluded_reach cache_entry_mark cache_free_member(proj1 cache_free_checked)p s cache_body u C X R)as Bad.
rewrite(proj2 cache_free_checked)in Bad;discriminate Bad.
Qed.

Lemma skipped_return_state {F}(s t:state 64 F)g e:evaluate(If g(panLang.Return e)Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn [evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E].
Qed.

Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

Local Lemma storage_get_binding:after_storage_mark=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.

(* Entries: from the read-mark state, the witness storage cache instance reaches every
   ws_storage_trie entry unchanged, with the heap pointer there. *)
Theorem storage_cache_entries input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark before ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->
heap_ptr_at before h ->w2n h<=w2n heap_limit ->witness_storage_cache before h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->
reached after_storage_mark before cache_body cache ->
exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & e & No & _)];[discriminate Bad|inversion No]. }
match goal with Enter:Qz81.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs & _ & Lookup & _) end.
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in * end.
assert(C1:code en1=guest_table)by exact Cb.
unfold cache_reader_body in Tail,R1;cbn[function_body guestFn_ws_get_storage body]in Tail,R1.
(* the ws_storage_root_of binding *)
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p1 & u1 & E1 & T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T1);
first[exact C1|match goal with Enter:Qz81.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A) end]].
match goal with
| Enter:Qz81.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in *;set(z0:=y)in *
end.
pose proof Enter1 as(vs1 & _ & Look1 & _).
assert(RootDecl:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite <-Eb in RootRun;change(evaluate(function_body guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(function_body guestFn_ws_storage_root_of)e0).
{ rewrite <-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite <-storage_get_binding in R2.
destruct(returning_account_witness_keeps_storage_cache_sr input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(witness_cache_frame_eq before e0 h ws item eq_refl WC)RootRun Clock)as(stop & Hz & Bz & Wz & _).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in * end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=guest_table)by exact(proj1(mapped_preserved _ _ _ _ RootRun Me0)).
(* the memeq binding *)
destruct(reach_first _ _ _ _ T1)as[(Bad & _)|(p2 & v2 & E2 & T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:Qz81.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A) end]].
match goal with
| Enter:Qz81.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in *;set(z2:=y)in *
end.
pose proof Enter2 as(vs2 & _ & Look2 & _).
assert(EqDecl:exists ps sh,FLOOKUP guest_table(strlit "memeq")=Some(ps,(function_body guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps & sh & EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite <-Eb2 in EqRun.
assert(EqFr:state_frame z2=state_frame e1)by exact(comparison_preserves_frame e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in * end.
assert(Cu2:code u2=guest_table).
{ change(code(state_frame u2)=guest_table);change(code(state_frame z2)=guest_table);rewrite EqFr;exact Cu1. }
(* the empty-root test *)
destruct(reach_first _ _ _ _ T2)as[(Bad & _)|(p3 & v3 & E3 & T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(skipped_return_state _ _ _ _ Skip)as Same;subst w end.
(* the ws_storage_trie binding *)
destruct(reach_first _ _ _ _ T3)as[(Bad & _)|(p4 & v4 & E4 & T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:Qz81.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A) end]].
match goal with Enter:Qz81.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4 & _ & Look4 & _).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate Look4].
assert(Fr:forall x,state_frame x=state_frame u2 ->state_frame x=state_frame z0).
{ intros x Ex;rewrite Ex;change(state_frame z2=state_frame z0);rewrite EqFr;reflexivity. }
destruct(reach_first _ _ _ _ T4)as[(_ & <-)|(p5 & v5 & E5 & T5)].
- lazymatch goal with|-exists _,heap_ptr_at ?c _ /\_=>
assert(F0:state_frame c=state_frame z0)by(apply Fr;reflexivity);
exists stop;split;[change(heap_ptr_at(state_frame c)stop);rewrite F0;exact Hz|exact(witness_cache_frame_eq z0 c stop ws item F0 Wz)] end.
- exfalso;unfold cache_body in E5;cbn[function_body guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(no_cache_reach _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.

(* joint_index_step with the Entries premise discharged by storage_cache_entries. *)
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
End Qz1eeb.

Module Qz1eec.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz31e Qz173 Qz318 Qz1067 Qz1073 Qz1d13.

Definition cache_guard (p:prog 64):=
cache_entry_mark p ||
match p with
| panLang.Call _ f _ | DecCall _ _ f _ _ =>
bool_decide(f=strlit "ws_get_storage") && negb(bool_decide(p=after_storage_mark))
| _=>false end.
Definition outside_trie f:=negb(bool_decide(f=strlit "ws_storage_trie")).
Definition before_trie:=excludes_site cache_guard outside_trie.
Definition checked_reader (d:funname*(list(varname*shape)*(prog 64*shape))):=
bool_decide(fst d=strlit "ws_get_storage")||excluded_entry cache_guard outside_trie d.
Example checked_reader_table:forallb checked_reader(functions guestAst)=true.
Proof. vm_compute;match goal with |-context[?d (?a = ?b)]=>destruct(d(a=b));[reflexivity|congruence]end. Qed.

Lemma checked_reader_lookup fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb checked_reader fs=true ->
f<>strlit "ws_get_storage" ->outside_trie f=true ->before_trie b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [v|] eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold checked_reader,excluded_entry in T;cbn [fst snd] in T;rewrite A in T;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.

Lemma reader_or_guard {F} p(s:state 64 F) f args b ls rt:
code s=guest_table ->Qz81.entry_call s f args b ls rt ->calls_here p f args ->
negb(cache_guard p)=true ->outside_trie f=true ->before_trie b=true \/p=after_storage_mark.
Proof.
intros C (vs & _ & L & _) Here Good A.
destruct(decide(f=strlit "ws_get_storage"))as[->|N].
- right;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[_ Test].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
change(bool_decide(strlit "ws_get_storage"=strlit "ws_get_storage"))with true in Test;
rewrite Bool.andb_true_l in Test;apply Bool.negb_false_iff in Test;now apply bool_decide_spec in Test.
- left;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(checked_reader_lookup _ _ _ _ _ D checked_reader_table N A).
Qed.

Lemma trie_edge {F} p (s:state 64 F) q u:code s=guest_table ->
child_run p s q u ->before_trie p=true ->before_trie q=true \/p=after_storage_mark.
Proof.
intros C Step;destruct Step;unfold before_trie;cbn [excludes_site];intros Q;
try solve[left;exact Q];apply andb_true_iff in Q as [Good Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;left. clear Good;destruct(negb _);tauto.
- apply(reader_or_guard (panLang.Call kind f args) _ _ _ _ _ _ C H (conj eq_refl eq_refl) Good).
destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(reader_or_guard (DecCall key sh f args q) _ _ _ _ _ _ C H (conj eq_refl eq_refl) Good);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Theorem sload_cache_origin {F}(h en:state 64 F):
code h=guest_table ->reached(function_body guestFn_op_sload)h cache_body en ->
exists before,reached(function_body guestFn_op_sload)h after_storage_mark before /\
reached after_storage_mark before cache_body en.
Proof.
intros C R;assert(All:forall p u,reached(function_body guestFn_op_sload)h p u ->
before_trie p=true \/exists before,reached(function_body guestFn_op_sload)h after_storage_mark before /\
reached after_storage_mark before p u).
{ intros p u Site;induction Site;[left;vm_compute;reflexivity|].
destruct IHSite as[Safe|(v & At & Within)].
- destruct(trie_edge _ _ _ _ (path_code _ _ C _ _ Site) H Safe)as[S| ->];[left;exact S|].
right;eexists;split;[exact Site|eapply reached_child;[apply reached_root|exact H]].
- right;exists v;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.

Import SourceSemantics Parameters.
Import Qz1eea Qz1eeb Qz11c8 Qz18 Qz1e Qz5d5 Qz2ac Qz159 Qz4f Qzc0d Qz44f Qz8b8 Qze3.

Definition sload_before_world {F}(start h:state 64 F):=
forall before,reached(function_body guestFn_op_sload)h after_storage_mark before ->
exists hp ws item,heap_ptr_at before hp /\w2n hp<=w2n heap_limit /\
witness_cache_after_workspaces start ws /\witness_storage_cache before hp ws item.

Theorem sload_cache_from_mark input ctxt s0 k sys h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->
reached main sys(function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
sload_before_world start h -> cache_at_sload h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(sload_cache_origin h en (path_code _ _ (proj1 M) _ _(reached_trans _ _ _ _ _ _ Sys At)) Cache)
as(x & Mark & Tail).
destruct(Before x Mark)as(hp & ws & item & Heap & Limit & Work & Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(storage_cache_entries input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))Tail)as(next & H & R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End Qz1eec.

Module Qz1eed.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import Qz3 Qz17c Qz318 Qz1a9 Qz32a Qz6ad Qz152b Qze2e Qz876 Qz11ce Qz927 Qz8e9 Qz5d5 Qzc3e Qze1 Qz81 Qz11c8 Qzc54 Qze3 Qz8e8 Qz5 Qz1e Qz889 Qz17e9 Qz159 Qz4f Qze30 Qzc0d Qzab6.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).
Theorem dispatch_nibble_origin input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Root Later.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _
(path_code _ _ C _ _ Visit) Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Visit).
Qed.
Local Example witness_decode_keeps_cache_pointer_sr:
keeps_key(strlit "ws")outside_state_init root_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_root_cache input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys root_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at en base ->w2n hp<=w2n base<=w2n heap_limit ->
witness_cache_after_workspaces start ws ->witness_storage_cache en hp ws item ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,heap_ptr_at last stop /\ w2n base<=w2n stop<=w2n heap_limit /\ witness_storage_cache last stop ws item /\
(forall lo hi,protected_witness_forest en ws hp lo hi ->protected_witness_forest last ws hp lo hi) /\
witness_older_frame start en last hp.
Proof.
intros D start Sys Visit Prior Saved H (Fit & Max) Workspace Cache Run Time.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(path_code _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
assert(Ptr:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(dispatch_nibble_origin input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(returning_marked_heap_floor root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop & Stop & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (root_read,en) Ce
witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:witness_older_frame start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr (Front & Below & (saved_nib & Binding & Old)).
rewrite Startup in Binding;injection Binding as <-.
apply(witness_word_kept_sr en last addr ret Ce);[|exact Run].
exact(initialized_witness_word_sr input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia) Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(witness_cache_word_frame en last hp stop ws item Cache ltac:(lia) Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(protected_witness_forest_frame en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qz1eed.

Module Qz1eee.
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
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import Qz1eec Qz1eea Qz3 Qz14b Qz1eed Qz318 Qz44f Qz1a9 Qz23 Qz44a Qz18 Qz2ac Qz5d5 Qz1067 Qze1 Qz630 Qz81 Qz8b8 Qz11c8 Qz54 Qze3 Qz5 Qz1e Qz1eeb Qz1073 Qz11d0 Qz1d13 Qz159 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

Local Lemma storage_get_binding:after_storage_mark=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.

(* Entries: from the read-mark state, the witness storage cache instance reaches every
   ws_storage_trie entry unchanged, with the heap pointer there. *)
Theorem dispatch_cache_entries input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys after_storage_mark before ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->
heap_ptr_at before h ->w2n h<=w2n heap_limit ->witness_storage_cache before h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->
reached after_storage_mark before cache_body cache ->
exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & e & No & _)];[discriminate Bad|inversion No]. }
match goal with Enter:Qz81.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs & _ & Lookup & _) end.
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in * end.
assert(C1:code en1=guest_table)by exact Cb.
unfold cache_reader_body in Tail,R1;cbn[function_body guestFn_ws_get_storage body]in Tail,R1.
(* the ws_storage_root_of binding *)
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p1 & u1 & E1 & T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T1);
first[exact C1|match goal with Enter:Qz81.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A) end]].
match goal with
| Enter:Qz81.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in *;set(z0:=y)in *
end.
pose proof Enter1 as(vs1 & _ & Look1 & _).
assert(RootDecl:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite <-Eb in RootRun;change(evaluate(function_body guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(function_body guestFn_ws_storage_root_of)e0).
{ rewrite <-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite <-storage_get_binding in R2.
destruct(dispatch_root_cache input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(witness_cache_frame_eq before e0 h ws item eq_refl WC)RootRun Clock)as(stop & Hz & Bz & Wz & _).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in * end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=guest_table)by exact(proj1(mapped_preserved _ _ _ _ RootRun Me0)).
(* the memeq binding *)
destruct(reach_first _ _ _ _ T1)as[(Bad & _)|(p2 & v2 & E2 & T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:Qz81.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A) end]].
match goal with
| Enter:Qz81.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in *;set(z2:=y)in *
end.
pose proof Enter2 as(vs2 & _ & Look2 & _).
assert(EqDecl:exists ps sh,FLOOKUP guest_table(strlit "memeq")=Some(ps,(function_body guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps & sh & EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite <-Eb2 in EqRun.
assert(EqFr:state_frame z2=state_frame e1)by exact(comparison_preserves_frame e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in * end.
assert(Cu2:code u2=guest_table).
{ change(code(state_frame u2)=guest_table);change(code(state_frame z2)=guest_table);rewrite EqFr;exact Cu1. }
(* the empty-root test *)
destruct(reach_first _ _ _ _ T2)as[(Bad & _)|(p3 & v3 & E3 & T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(skipped_return_state _ _ _ _ Skip)as Same;subst w end.
(* the ws_storage_trie binding *)
destruct(reach_first _ _ _ _ T3)as[(Bad & _)|(p4 & v4 & E4 & T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:Qz81.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A) end]].
match goal with Enter:Qz81.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4 & _ & Look4 & _).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate Look4].
assert(Fr:forall x,state_frame x=state_frame u2 ->state_frame x=state_frame z0).
{ intros x Ex;rewrite Ex;change(state_frame z2=state_frame z0);rewrite EqFr;reflexivity. }
destruct(reach_first _ _ _ _ T4)as[(_ & <-)|(p5 & v5 & E5 & T5)].
- lazymatch goal with|-exists _,heap_ptr_at ?c _ /\_=>
assert(F0:state_frame c=state_frame z0)by(apply Fr;reflexivity);
exists stop;split;[change(heap_ptr_at(state_frame c)stop);rewrite F0;exact Hz|exact(witness_cache_frame_eq z0 c stop ws item F0 Wz)] end.
- exfalso;unfold cache_body in E5;cbn[function_body guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(no_cache_reach _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.

Theorem dispatch_cache_from_mark input ctxt s0 k sys h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->reached Qz1e.entry_call start main sys ->
reached main sys(function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
sload_before_world start h -> cache_at_sload h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(sload_cache_origin h en (path_code _ _ (proj1 M) _ _(reached_trans _ _ _ _ _ _ Sys At)) Cache)
as(x & Mark & Tail).
destruct(Before x Mark)as(hp & ws & item & Heap & Limit & Work & Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(dispatch_cache_entries input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))Tail)as(next & H & R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End Qz1eee.

Module Qz1eef.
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
Import Qzcc9 Qz17c Qz1a9 Qz32a Qz6ad Qz152b Qzd13 Qz876 Qz8e9 Qz8eb Qze1 Qz81 Qze3 Qz8e8 Qz5 Qz1e Qzab6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Theorem dispatch_nibble_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys p u ->allocated_before_block u nibble_key 64.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.

Lemma dispatch_block_same {F}(s t:state 64 F) p:code s=guest_table ->
reached frame_dispatch_call s p t ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Proof.
intros C Path.
exact(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)frame_dispatch_call s p t C
ltac:(vm_compute;reflexivity) Path)).
Qed.
End Qz1eef.

Module Qz1ef0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzbcc Qz459 Qz4f5 Qz1d1e Qz1c0f Qz1ee9 Qz1d14 Qz1d26 Qz3 Qz17c Qz1eef Qz318 Qz1c03 Qz1383 Qz44f Qz1a9 Qz3ac Qz333 Qzcfc Qz11ff Qzaac Qz18 Qz2ac Qz5d5 Qz5f7 Qz454 Qz1024 Qze1 Qz630 Qz81 Qz8b8 Qz55 Qz12c5 Qze3 Qz5 Qz1010 Qz1e Qz63 Qz4f Qz1dbf Qz1ee8 Qzcf1.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=is_call_to(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(excluded_entry leaf_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry leaf_site init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qz17c.entry_ok nibble_buffer gs_allow)(functions guestAst)=true /\
Qz17c.keeps_key nibble_buffer gs_allow witness_optional=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem dispatch_account_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys witness_optional s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(witness_optional,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Arena:guest_arenas s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(paired_source_arena leaf_site start s witness_optional lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp & fp & top & (H & _) & _ & L & _).
destruct(dispatch_nibble_order input ctxt s0 k sys witness_optional s D Sys Path)as(bs & nib & G & N & Below).
assert(Nib:forall p u,reached witness_optional s p u ->FLOOKUP(globals u)nibble_buffer=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_same)_ _ _ _ C (proj2 nibble_same)A));exact N. }
assert(Fl:pointer_property(above_floor 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n sponge_frontier<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n heap_limit<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n heap_limit).
{ rewrite(dispatch_block_same sys s _ (path_code _ _ (proj1 M) _ _ Sys) Path),Base in G;injection G as <-;exact BsBound. }
refine(witness_high_cell_frame s t a nib _ 0 C ltac:(lia) ltac:(lia) Top Nib Fl
(witness_layout_direct start s M B Root) _ Run Logic.I).
refine(witness_decoder_high start s a sp M B (installed_root_constants input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(reached_exit_clock _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(paired_source_arena decode_site start u decode_call lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem dispatch_storage_root_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_ws_storage_root_of)s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[function_body guestFn_ws_storage_root_of body]in Run.
destruct(lexical_binding_return _ s s t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z & last & En & Body & L & Post & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(witness_optional,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys witness_optional(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_ =>
pose proof(read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity)
y last _ (lreach_code _ _ _ _ C L) Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(dispatch_account_high input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Theorem dispatch_reads_from_trie input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start main sys ->reached main sys world_body x ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals x) ->lower<=clock t ->
evaluate(world_body,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
storage_trie_frames x sp lower floor ->world_state_reads x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(storage_cursor_at x y world_body sp site Mx Ptr (proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(reached_return_time _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K (N.le_trans _ _ _ Time T) Body)].
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (lreach_code _ _ _ _ (proj1 Mx)At) En Fn)as ->.
intros a A;exact(dispatch_storage_root_high input ctxt s0 k sys _ z sp lower val base D M B Sys
(reached_trans _ _ _ _ _ _ Path Call) U P Base Limit K (N.le_trans _ _ _ Time T) Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End Qz1ef0.

Module Qz1ef1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1c28 Qz1c11 Qz1d14 Qz1d24 Qz3 Qz1eef Qz1899 Qz1d23 Qz1a9 Qz11ff Qz18 Qz1024 Qze1 Qz81 Qze3 Qz5 Qz1010 Qz1e Qz8e Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Lemma dispatch_trie_frame input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys world_body s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
forall site x,lreach world_body s site x ->
Qz81.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
unchanged_above x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _ L))as Site.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(dispatch_nibble_order input ctxt s0 k sys site x D Sys Site)as(bs' & nib & B & N & Bound).
rewrite(dispatch_block_same sys x _ (path_code _ _ (proj1 M) _ _ Sys) Site),G in B;injection B as <-.
assert(Fn:FLOOKUP guest_table(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(function_body guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(trie_lookup_frame (set_locals ls(dec_clock x))t v nib C N ltac:(lia) Run)as(_ & Keep).
intros a A;change scratchStart with (w2n heap_limit)in A;exact(Keep a ltac:(lia)).
Qed.

Theorem dispatch_read_frames input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
world_sites h rec ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run (Ms & _) Bank.
destruct(proj1(proj2(proj1 Bank)))as(base & cap & top & _ & _ & Ptr & Bound & _).
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Ms) En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1024.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(world_read_at (set_locals ls(dec_clock s))top (w2n rec) Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena & Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call (or_introl Root) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_introl Trie)) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_intror Hash)) Entry Body).
- intros a A;exact(dispatch_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _ (executing_stack_floor s ev rec(proj1 Bank))A)).
Qed.
End Qz1ef1.

Module Qz1ef2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c24 Qz1c26 Qz3 Qz1c2c Qz1899 Qz188a Qz152d Qz1387 Qz1528 Qz1a9 Qzde Qz127b Qz1c2d Qzd52 Qz473 Qz1019 Qz1bef Qz18 Qzdf7 Qzf19 Qze97 Qz5 Qz1d12 Qz1010 Qz8f2 Qz6ac Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import ListNotations.
Definition transient_writers f:=bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "set_transient_storage").
Lemma transient_checked:create_checked transient_writers(function_body guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem transient_light {F}(h t o:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
qbb o ev rec h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
qbb o ev rec t.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(gc_direct_keep h t o ev rec _ r transient_writers transient_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold transient_writers in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At (Bank & Buf) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1 Bank))as Floor.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt rv kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
refine(high_keys_banks o x z ev rec Fr Gap _ _ Bank Buf);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt rv z At (Bank & Buf) En Body Flow.
pose proof(executing_stack_floor x ev rec(proj1 Bank))as Floor.
refine(high_keys_banks o x z ev rec Fr Gap _ _ Bank Buf).
+ exact(transient_frame_keys x z args b ls rt rv (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt rv
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Floor Addr)).
Qed.

Theorem transient_dispatch {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
qbb s ev rec t.
Proof.
intros Ms Fr Gap St Buf R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
refine(simple_dispatch_handler s t ev rec 93 ltac:(cbn;tauto) Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh Live z r Body Flow.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
refine(transient_light h z s bs pl rows n bo arr tx log builder msg fence first ev rec kb r
Mh Ready (proj1(proj1(proj1(proj1 Live)))) Fr Gap _ Fit Before After _ _ _ Order Live Body Flow);
now rewrite G.
Qed.
End Qz1ef2.

Module Qz1ef3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1d10 Qz188a Qz1a9 Qzde Qz127b Qz23 Qz1aac Qz1aad Qzd52 Qz1bef Qz1ef2 Qz18 Qz2ac Qz81 Qze97 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition transient_journal (s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Theorem transient_initialized input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->transient_journal s ev rec ->qbb s ev rec t.
Proof.
intros D start Site Fetch Run St Buf Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
exact(transient_dispatch s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
(path_mapped _ _ _ _ M Site) Fr Gap St Buf R Key ltac:(change sourceBase with 2701131776 in Lo;lia)
Space Before After J Cap Sk Order Fetch Run).
Qed.
End Qz1ef3.

Module Qz1ef4.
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
Import Qz3c9 Qz1899 Qz188a Qz44f Qz4a Qzde Qz12bc Qz1aff Qz2c Qze97 Qz5 Qz1895.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition receipt_root {F}(s:state 64 F) msg:=
exists bs pl rows n bo arr tx log builder fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs.

Lemma receipt_root_indexes {F}(s:state 64 F)msg bs pl rows n bo arr tx log builder other fence first:
receipt_root s msg ->lookup_indexes s bs pl rows n bo arr tx log builder other fence first ->
w2n sponge_frontier<=w2n bs /\
exists p rs count b ar lg tag f j,lookup_indexes s bs p rs count b ar tx lg tag msg f j.
Proof.
intros(b0 & p & rs & count & b & ar & t0 & lg & tag & f & j & R & Low)(T & Index).
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & V & _).
pose proof T as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G & H & _).
rewrite G in B;injection B as <-;rewrite H in V;injection V as <-.
split;[exact Low|exists p,rs,count,b,ar,lg,tag,f,j;exact(conj R Index)].
Qed.

Lemma receipt_root_low {F}(s:state 64 F)msg:
receipt_root s msg ->w2n(msg+n2w 32)%w+8<=scratchStart.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & first &
(hp & _ & _ & _ & _ & _ & Limit & _ & _ & _ & Fit & Top & _) & _).
change(w2n hp<=scratchStart)in Limit.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma below_cell {F}(a:state 64 F)ev rec x v:
w2n x+8<=scratchStart ->executing_stack_state a ev rec ->memory a x=v ->cellP a ev rec x v.
Proof.
intros Low St Eq;split;[exact St|split;[|exact Eq]].
destruct St as((_ & _ & _ & base & sp & cap & fp & top & B & _ & _ & _ & _ & Floor & _) & _).
intros b c Bb Cc;rewrite B in Bb;injection Bb as <-;left;lia.
Qed.

Lemma below_slot {F}(a:state 64 F)ev rec x:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->w2n x+8<=scratchStart ->
kept_class ev rec x /\handler_outside ev rec x /\cellP a ev rec x(memory a x).
Proof.
intros Fe Gap Live Low.
pose proof(executing_stack_floor a ev rec Live)as Floor.
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(A:forall i,i<=232 ->x<>(ev+n2w i)%w).
{ intros i Size E;rewrite E,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Low|intros i I;apply A;cbn in I;lia]|].
split;[split;[intros i I;apply A;cbn in I;lia|]|exact(below_cell a ev rec x _ Low Live eq_refl)].
intro E;rewrite E,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1ef4.

Module Qz1ef5.
Import Qz1824.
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
Import Qz1c31 Qz185b Qz182c Qz184f Qz107e Qz8b7 Qzd4 Qz1386 Qz16b5 Qz184e Qz4a Qzd52 Qz1ba Qz18 Qz177b Qz1765 Qz5 Qz670 Qz140e Qz159 Qz129f Qz4f.
Import Qzd65 Qz1321 Qz156b Qzc08 Qze97 Qz156a Qze99 Qz6a5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition storage_live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64) L (r:table_instance):=
(exists hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
inner_extended s bs pl rows n bo arr tx log builder msg fence first L /\List.In r(L++(old++fresh)++warm)).
Definition storage_live_cell {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qz8b7.builder_region)(msg fence first:word 64) L (a:word 64):=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a \/
exists r b len,storage_live_row s bs pl rows n bo arr tx log builder msg fence first L r /\instance_segments r b len /\contained_word b len a.
Section StorageFrame.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qz8b7.builder_region)(msg fence first hp stop:word 64)(L:list table_instance).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a.
Lemma storage_row_keep r b len a:storage_live_row s bs pl rows n bo arr tx log builder msg fence first L r ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem storage_live_tables:
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq & old & fresh & warm & Lay) Ext.
pose proof Lay as(Hq & _).
pose proof(heap_fold s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r & b & len & I & Sg & C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(storage_row_keep r b len a);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(storage_row_keep r b len x);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End StorageFrame.

Definition storage_witness_keys:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;
builder_index_name false;journal_key;strlit "journal";strlit "journal_cap"].

(* A witness cache may grow into fresh memory. Preserve just the live
   table segments, the pre-message catalog and the four early words. *)
Theorem storage_witness_frame {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L hp top:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->G s ->R s ->w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
(forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a) ->
((forall a,driver_input_word head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros builder G R M (Pair & (Warm & Fields) & Early) Rows After O BA Low Ptr Pt Al Span Names D B Slab Initial Keep.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h Ptr(proj1 Lay))as E;subst h.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;now left).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;now left).
split.
- intros LowKeep;split.
+ refine(beacon_key_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
M Pair Lay Pt Al Span BG TG _ _ D B Low ltac:(lia) ltac:(lia) Slab _).
* apply Names;cbn;tauto.
* intros [];apply Names;cbn;tauto.
* intros a [C|[C|[C|(r & b & len & I & S & C)]]];apply Keep;[now left|right;now left|right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror I)))).
+ pose proof(w2n_lt hp);split.
* split.
-- apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Keep;right;right;now left|exact Warm].
-- apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
* intros a E;rewrite <-(Early a E).
destruct E as[Old|New];[exact(Initial a Old)|exact(LowKeep a (or_intror New)(proj1 New))].
- destruct(storage_live_tables s t bs pl rows n bo arr tx log builder msg fence first hp top L Ptr Pt Al
Span D B Keep BG TG RM Ext)as((ht & old' & fresh' & warm' & New) & Et).
pose proof(heap_fold t top ht Pt(proj1 New))as E;subst ht.
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp top old fresh warm old' fresh' warm' L
Rows Lay New (proj1 Span) After D B _ _ _ Et _ _).
+ intros k I;apply Names;cbn in I|-*;tauto.
+ intros a C;apply Keep;right;now left.
+ intros a C;apply Keep;right;right;right;now left.
+ intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
+ intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qz1ef5.

Module Qz1ef6.
Import Qzd5d Qzdf6 Qzd65 Qz670.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Import Qze99 Qze97 Qz8eb.
Import Qz1055 Qzeed Qzebc Qzef0 Qz1056.
Import Qz106e Qz106d Qz1072 Qz1067 Qz1074 Qz1073 Qz1075 Qz1076 Qzfe2 Qz64f Qz629 Qz649 Qz18 Qzefe Qz5bf Qz3ac Qz333 Qz600 Qz0 Qz1e Qz54 Qzef Qz378 Qz632 Qz630 Qz3de Qzcfc.
Local Abbreviation body:=after_storage_mark.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz1077 Qz8e8 Qzab6.
Local Example suffix_keeps_nibble : keeps_key nibble_key after_mpt_calls body=true.
Proof. vm_compute; reflexivity. Qed.
Theorem storage_suffix_input_word input ctxt s0 k sys s t rv nib cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at s cap ->w2n cap<=w2n heap_limit ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n sponge_frontier<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n /\contained_word b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
storage_cache_sites s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low (b & n & Region & Cell & BL & Size & Top) Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C;pose proof Cell as [Lo End].
refine(checked_returning_heap_frame body s (word_points_to a(memory s a)) index_query_leaf 14 body C _ ltac:(vm_compute;reflexivity) s t rv (reached_root _ _) Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(reached_trans _ _ _ _ _ _ Root Here)as All.
pose proof(reached_exit_clock _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold index_query_leaf in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(storage_cache_setter_source s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(observed_output_floor table_set_entry_observer body s en setter (w2n cap) setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi))) Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(reusable_set_segment en z hp row key value val Ready Ptr Limit (path_mapped _ _ _ _ M All) T K V Done b n a BL Size ltac:(lia) (proj1(apart_as_segments _ _)Sep b n Region) Cell).
- lookup_merge_table_body Look (function_body guestFn_decode_account_from_leaf).
exact(storage_account_decoder_word start s en z cap a lower val M Base Root U P (installed_root_constants _ _ _ k D) H Hi ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(storage_trie_word en z nib a val (path_code _ _ C _ _ Here) K Low Done).
- lookup_merge_table_body Look (function_body guestFn_keccak256).
exact(storage_witness_hash_word start s en z cap a val M Base Root H Hi ltac:(lia) ltac:(lia) Here Done).
- lookup_merge_table_body Look (function_body guestFn_decode_witness_to_mpt).
exact(storage_witness_decoder_word start s en z cap a lower val M Base Root U P H Hi ltac:(lia) ltac:(lia) Here Done ltac:(lia)).
- lookup_merge_table_body Look (function_body guestFn_rlp_validate_items).
exact(storage_validator_word start en z a lower val M Base All U P ltac:(lia) ltac:(lia) Done).
Qed.
End Qz1ef6.

Module Qz1ef7.
Import Qz1824.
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
Import Qz181f Qz182c Qz1ef5 Qz8b7 Qz2f2 Qz3 Qz17c Qz450 Qz16b5 Qzc08 Qz1c05 Qz1850 Qz44f Qz184e Qz4a Qz23 Qzd52 Qz455 Qz18 Qz8e9 Qz2ac Qz5d5 Qz1067 Qz31e Qz81 Qzc54 Qze3 Qz5 Qz670 Qz1e Qz1073 Qz1ef6 Qz1077 Qz140e Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qz17c.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
storage_witness_keys=true.
Proof. vm_compute; reflexivity. Qed.
Definition storage_read_regions {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L b len:=
((b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/(b=log /\len=journal_bytes) \/
exists r,storage_live_row s bs pl rows n bo arr tx log builder msg fence first L r /\instance_segments r b len) \/
(b=log /\len=w2n fence-w2n log) \/ (b=pl /\len=64) \/ (b=bo /\len=72).

Theorem storage_witness_split input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
((forall a,driver_input_word head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k storage_witness_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=journal_bytes)by reflexivity || (vm_compute;discriminate).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
refine(storage_witness_frame head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp top
Ms Gs Rs After O BA DirLow H P Al' Span Names D Byte _ _ _).
- intros a A E;apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold contained_word;lia|lia|lia|lia|lia].
- assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(early_below_heap s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs)) H (bo+n2w 64)%w ltac:(unfold system_early_catalog_cells;cbn[List.In];tauto))as B.
rewrite frame_slot_offset in B by(pose proof(w2n_lt arr);lia);lia. }
pose proof(w2n_lt hp);intros a [<-|[<-|[<-|[<-|[]]]]].
all: first [apply(W pl 64 _);[right;right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia|rewrite frame_slot_offset by lia;lia]
|apply(W bo 72 _);[right;right;right;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia|rewrite frame_slot_offset by lia;lia]].
- intros a I.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log journal_bytes a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
Qed.

Definition storage_input_prefix (pl b:word 64) (len:N):=
b=n2w 88 /\len=w2n pl-88.

Theorem storage_witness_joint input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
FLOOKUP(globals head)nibble_key=Some(ValWord nib) ->
storage_cache_sites s (storage_input_prefix pl) ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
G t /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound HeadNib Prefix Cache Run Time.
destruct(storage_witness_split input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(Next & Rows).
split;[apply Next|exact Rows].
intros a A Low.
destruct A as[Old|(_ & _ & Sfront & _ & Gap)].
- pose proof(w2n_lt arr);destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Low by lia;lia.
- pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower (storage_input_prefix pl)
Decl Sys At U Pair H Limit Nib Sfront (Gap nib HeadNib));[|exact Prefix|exact Run|exact Time].
exists (n2w 88:word 64),(w2n pl-88);split;[split;reflexivity|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n a)in Sfront;lia.
Qed.
End Qz1ef7.

Module Qz1ef8.
Import Base Classical.
Import words.
Import Qz1ef7 Qzc08 Qz670.
Open Scope N_scope.

(* The location predicate is expanded to avoid depending on the dispatch
   proof that produces it. Both alternatives lie above the input prefix. *)
Lemma cache_input_gap (pl bs msg:word 64) item :
88<=w2n pl ->w2n pl<=w2n msg+176 ->
(forall c k,instance_segments item c k ->
(w2n pl+64<=w2n c /\ w2n c+k<=w2n bs) \/ w2n msg+176<=w2n c) ->
apart_from (storage_input_prefix pl) item.
Proof.
intros Low High Loc b n c k [-> ->] In.
destruct(Loc c k In)as[[L _]|L];left;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz1ef8.

Module Qz1ef9.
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
Import Qz76 Qz3ae Qz44c Qz3 Qz17c Qz450 Qz138d Qz318 Qz32a Qz23 Qz3ad Qz6ad Qz138f Qz876 Qz44a Qz7 Qz41a Qz453 Qz18 Qz2ac Qze1 Qz31e Qz81 Qz88f Qz3ab Qz330 Qz32b Qze3 Qz138e Qz8e8 Qz5 Qz1e Qz44d Qz8e6 Qz890 Qz159 Qz173 Qz8f Qz63 Qz11c6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition allocates_ws(p:prog 64):=match p with
|panLang.Call(Some(Some(Global,k),None)) f _=>bool_decide(k=strlit "ws" /\f=strlit "alloc")
|_=>false end.
Example ws_key_marks:
forallb(excluded_entry allocates_ws key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry allocates_ws writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem evm_key_before_world {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->allocates_ws p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_start_global s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+128)Ct _ allocates_ws (proj2 ws_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma ws_key_action_before {F} p q(e u:state 64 F)target:
code e=guest_table ->excludes_site allocates_ws key_startup_callees p=true ->allocates_ws target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 ws_key_marks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma ws_key_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site allocates_ws key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->allocates_ws p=true ->reached(key_spine xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(key_startup_state e(List.app xs [evm_start])))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(ws_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(evm_key_before_world e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Run M)) Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(ws_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem world_allocation_evm_key {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->allocates_ws p=true ->reached Qz1e.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(ws_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(ws_key_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.


Import SourceSemantics.
Import Ast.
Import Parameters.

Local Transparent guest_table.
Example ws_pointer_after_init:
forallb(Qz17c.entry_ok(strlit "ws")after_init_name)(functions guestAst)=true /\keeps_key(strlit "ws")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem key_before_world_at_tail input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->
exists kb ws,FLOOKUP(globals st)evm_key_name=Some(ValWord kb) /\
FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws) /\w2n kb+128<=w2n ws.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D). }
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:initialized_attempt_tail<>discard "state_init" state_setup_args)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
pose proof(path_code _ _ (proj1 M) _ _ P)as C.
assert(Fn:FLOOKUP guest_table(strlit "state_init")=
Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Returned). }
destruct(state_init_witness_cache_at_frontier (set_locals ls(dec_clock pre)) last v
(path_mapped _ _ _ _ M At) (installed_initializer_arenas input ctxt s0 k D _ At) Run)
as(hp & ws & bs & item & Ptr & Bound & Low & Named & Older & Incoming & Own).

assert(Alloc:reached Qz1e.entry_call start (allocate_global_bytes(strlit "ws")40)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[exact At|apply seq_left_run]. }
destruct(world_allocation_evm_key start _ (allocate_global_bytes(strlit "ws")40) M (declaration_base _ _ _ D) eq_refl Alloc)as(kb & _ & _ & _ & Key & base & H & BoundKey & _).
unfold heap_ptr_at in Incoming;rewrite Incoming in H;injection H as <-.
exists kb,ws;split;[|exact(conj(proj1 Own)BoundKey)].
change(FLOOKUP(globals last)evm_key_name=Some(ValWord kb)).
rewrite(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (function_body guestFn_state_init,set_locals ls(dec_clock pre)) (proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run).
exact Key.
Qed.

Theorem system_key_before_world input ctxt s0 k sys p s kb ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p s ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n kb+128<=w2n ws.
Proof.
intros D start Root Path Key World.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ Reach)as Cs.
pose proof(reached_trans _ _ _ _ _ _ From Path)as Site.
destruct(key_before_world_at_tail input ctxt s0 k st D Reach)as(key & world & Key' & World' & Room).
rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st p s Cs eq_refl Site)),Key' in Key.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st p s Cs (proj2 ws_pointer_after_init) Site)),World' in World.
injection Key as <-;injection World as <-;exact Room.
Qed.
End Qz1ef9.

Module Qz1efa.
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
Import Qz1684 Qz184e Qz1466 Qzc08.
Open Scope N_scope.

(* Only rows that witness a registered pointer need to be framed. *)
Lemma registered_sublist prior (L:list table_instance):
exists keep,forall q,List.In q keep <->List.In q L /\registered_storage_table prior(table_address q).
Proof.
induction L as[|q L [keep IH]].
- exists nil;cbn;tauto.
- destruct(classic(registered_storage_table prior(table_address q)))as[H|H].
+ exists(q::keep)%list;intro r;cbn;rewrite IH;split.
* intros[<-|R];tauto.
* tauto.
+ exists keep;intro r;rewrite IH;cbn;split;[tauto|].
intros([<-|I] & R);tauto.
Qed.

Lemma registered_rows {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
exists L,floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L /\
(forall q,List.In q L ->lo<=w2n(table_address q) /\
exists prior,rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior /\
registered_storage_table prior(table_address q)).
Proof.
intros(prior & State & Floor).
pose proof State as(rn & rows0 & Key & Cap & Dir & Hist & RM & OH & Ext & Cover).
destruct(registered_sublist prior rows0)as(L & I).
exists L;split.
2:{ intros q InL;apply I in InL as(_ & R);split;[exact(Floor _ R)|exists prior;auto]. }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+ intros q Hit;exact(Each q(Sub q Hit)).
+ intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+ intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.
End Qz1efa.

Module Qz1efb.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12b9 Qz12b4 Qz12b3.
Theorem optional_index_tail {scope:prog 64} input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys scope ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->lookup_key ex bs tx target ->state_frame mark=state_frame ex ->has_word mark(strlit "addr")target ->
evaluate(mark_read_call 8 "addr",mark)=(None,after) ->linked_code_cache after tx buf ->
reached scope ex (after_account_mark(function_body guestFn_get_account_optional))after ->
evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
lookup_indexes result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf (Tables & C & Tx & Bx) Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High & Fit)|(A & B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(high_account_read_mark mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(account_reads_frame ex mark tx Entry A) High Fit Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_block_index mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(block_index_frame ex mark _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(high_account_read_mark m z bs pl rows n bo arr tx log builder msg fence first target Rm (account_reads_frame after m tx Fm Aa) High Fit M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_block_index m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(block_index_frame after m _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
destruct(high_prestate_read_indexes input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys (reached_trans _ _ _ _ _ _ Site Where) U P Rz (conj Az Bz) Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 High Fit Read Time)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(heap_account_read_mark true mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_account_read_frame true ex mark tx target Entry A) Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_heap_block mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_block_read_frame ex mark _ _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj(forget_account_read_position false after tx target Aa)(forget_block_read_position after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(heap_account_read_mark false m z bs pl rows n bo arr tx log builder msg fence first target Rm (heap_account_read_frame false after m tx target Fm Aa) M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_heap_block m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(heap_block_read_frame after m _ _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
destruct(heap_prestate_read_indexes input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys (reached_trans _ _ _ _ _ _ Site Where) U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 Read Time)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
}
Qed.

Import Qz6f5 Qz12cd Qz1300 Qz12fe Qz1c57 Qz1cbb Qz8cc.
End Qz1efb.

Module Qz1efc.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qzd66.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621.
Import Qze31 Qzde Qz6f5 Qzf19 Qzf18 Qzf1a Qzf1c.
Import Qzdf7 Qzdef Qz9d Qze97 Qz670 Qzf1d Qzef6 Qzebc Qzeed Qzf0c.
Import Qze99 Qzc06 Qzf01.
Import Qz165b.
Lemma interval_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
child_access_rows s floor child a b ->child_message_links s child msg ->
memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->gas_cell t child off=gas_cell s child off) ->
child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first child floor a b G R (proj1 L)(proj2 L))as(h & H & Al & Lim & R').
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first child floor a b G R (proj1 L)(proj2 L))as(A & B).
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & Fence & Top & First & _).
assert(h=hp)by(change(heap_ptr_at s h)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as Prefix.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Sep;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End).
pose proof(proj1 Row)as Ready.
pose proof Row as((Base & Width & Wide & Rep) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
pose proof(table_segment_above_prefix s hp r bs base len Ready Seg (Sep _ _ base len Prefix Seg)).
apply Keep;lia. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)child i=load_table(memory s)child i)by(intros i I;unfold load_table;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply Keep;rewrite Off by lia;lia. }
destruct R' as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
split;[unfold child_access_rows;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold child_message_links in *;rewrite !C,!M by auto;exact L.
Qed.
End Qz1efc.

Module Qz1efd.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6a5 Qz4a Qz1e.
Local Opaque guestAst guest_table.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz4a.
Import Qz2ac Qz55.

Import Qz44f.
Import Qz1c6.
Import Qz54.
Import Qz8f2.
Import alignment.
Import Qz8c3.
Import alignment.
Import Qzdf7.
Import Qzde Qzf0c.
Import Qz8f2 Qz1280.
Import Qz12bc.
Local Opaque guestAst guest_table evaluate.
Import Qz1efb Qz6f5 Qz12cd Qz1300 Qz12fe Qz1c57 Qz1cbb Qz1cb9 Qzf21.
Theorem optional_read_post input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let opt:=function_body guestFn_get_account_optional in
reached Qz1e.entry_call start main sys ->reached main sys opt en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
frame_record child ->linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order (Ix & Handles) Key Mode Fr (_ & (floor & Rows) & Links) Sp Cap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.

pose proof Ix as(R & Cache & Ac & Bl).
assert(Phase:Qz1c57.account_key_phase true en tx target).
{ destruct Mode as[(Hi & Fit)|(Ar & Br)];[left;auto|now right]. }
unfold opt in Run;rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Run)as(after & Mark & Tail).
assert(A:reached opt en (after_account_mark opt)after).
{ unfold opt at 1;rewrite(proj1 installed_account_marks);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Mark)]. }
pose proof(account_read_mark_keeps_code_cache en after bs pl rows n bo arr tx log builder msg fence first (block_key_address bs) (Build_record_table 8 20 24 32) "addr" target R Cache (or_introl eq_refl) eq_refl Me Key Mark)as Ca.
pose proof(optional_index_tail input ctxt s0 k sys en en after t rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode eq_refl Key Mark Ca A Tail)as It.
pose proof R as(hp & _ & _ & _ & Hp & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
assert(W:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory en)msg off).
{ intros off Fit;unfold load_table;apply f_equal;apply(reached_optional_account_fenced_cell input ctxt s0 k sys en en after t target rv (msg+n2w off)%w lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark);try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold Qz12cd.ordered_message_handles in *.
split;[split;[exact It|unfold Qz12cd.ordered_message_handles;rewrite !W by lia;exact Handles]|].
split;[exact(proj1 It)|split].
- apply(reached_optional_account_access_rows input ctxt s0 k sys en en after t target rv child floor rowA rowB sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark Sp Cap Fr Links Rows);try assumption.
+ rewrite(proj1 Rows),(proj1 Links);exact(proj1 Handles).
+ rewrite(proj1(proj2 Rows)),(proj2 Links);exact(proj2 Handles).
- assert(Keep:forall off,off<=176 ->load_table(memory t)child off=load_table(memory en)child off).
{ intros off Bound;unfold load_table;apply f_equal.
apply(reached_optional_account_high_cell input ctxt s0 k sys en en after t target rv (child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark Sp);try assumption;
destruct Fr as(F & B & _);change scratchEnd with 2965299200 in B;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_message_links;rewrite !Keep by lia;rewrite !W by lia;exact Links.
Qed.

Import Qz1c49 Qz1c6 Qz3 Qz1 Qz450 Qz44f Qz23 Qz18 Qz2ac Qz64 Qz54 Qz55 Qz81 Qzbfc Qz906 Qze3 Qz5 Qzab5 Qz1e Qzddd.

Open Scope N_scope.

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.


Import Qz2ef Qz12de Qze3e Qz1c74 Qz1efc.
Theorem account_read_post input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let opt:=function_body guestFn_get_account in
reached Qz1e.entry_call start main sys ->reached main sys opt en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->has_word en(strlit "addr")target ->lookup_key en bs tx target ->
frame_record child ->linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
evaluate(opt,en)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key Mode Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(reached_optional_return_high input ctxt s0 k en t rv D Root Run)as(args & ls0 & result & z & A0 & L0 & Get0 & HighK).
unfold opt in Site,Run;rewrite get_account_shape in Site,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qze7.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).
destruct(optional_read_post input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB
D Sys Read U P Time Floor Order (lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) K
(lookup_key_data en e bs tx target Mode eq_refl eq_refl eq_refl) Fr
(linked_driver_same_data en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links) Sp Cap Get0)as(Iz & G & (floor & Rows) & L).
pose proof G as(hp & _ & _ & _ & Ptr & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in *.
destruct(returning_sequence empty_test final_account b last rv eq_refl Tail)as(u & Test & End).
assert(Eq:state_frame t=state_frame u)by exact(eq_trans Frame(direct_return_frame _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map (Qz450.declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia) Empty)as(next & H & _).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top & Hframe);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(lookup_handles_interval z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte (fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu (f_equal (@memory_globals HostMemory)Eq)
(f_equal (@memaddrs 64 HostMemory)Eq)(f_equal (@be 64 HostMemory)Eq))as It.
split;[exact It|split;[exact(proj1(proj1 It))|]].
assert(Slots:forall off,off=168 \/off=176 ->gas_cell t child off=gas_cell z child off).
{ intros off Dis;unfold gas_cell;apply HighK;destruct Fr as(F & B & _);change scratchEnd with 2965299200 in B;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(interval_child_rows z t bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB hp G Ptr Rows L
(eq_trans(f_equal (@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal (@be 64 HostMemory)Eq)Byte)
(fun a _ Bound=>eq_trans(f_equal (fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt & Lt).
split;[exists hp;exact Rt|exact Lt].
Qed.
End Qz1efd.

Module Qz1efe.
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
Import Qz1cfd Qzd4 Qz4a Qzde Qz2c Qz5.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.


Definition meter_cells {F}(s t:state 64 F) ev:=
forall i,i=32 \/i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i.

Lemma meter_operand {F}(s t:state 64 F)ev:
frame_record ev ->(forall a,operand_untouched ev a ->memory t a=memory s a) ->meter_cells s t ev.
Proof.
intros Fr W i I;apply W.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.
End Qz1efe.

Module Qz1eff.
Import Qz1cfe.
Import asm.
Import Qz1c6.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz1cfc Qz459 Qz454 Qz318 Qz5f7 Qz63 Qzf88 Qz1c61 Qz12e6 Qzf6f Qz18d Qz679 Qz54 Qz159.
Import extra.
Import Qzf6c Qz701 Qz18e Qze6b Qz1984 Qz1b27 Qz185 Qz1af7 Qz173 Qz4c6 Qz4b5 Qz4f5 Qz12fe.

Import Qz127b Qz1c67 Qz12c1 Qz1011 Qz491 Qzf72 Qz1a8.
Import Qz1efe Qz1cfd.
Lemma bal_pop_step_reads {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last v,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,v) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(banked_stack_invocation body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(binding_heap s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(meter_operand s z ev Fr);exact(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left].
2:{
destruct Entry as(vs & A & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)stack_lookup Look)as Eb;subst bd.
pose proof(pop_exception_memory (set_locals ls(dec_clock s)) z tag ex (proj1 Ms) Body)as Mem.
split;[|split;[split;[intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]].
2:{ exact(buffer_data_transfer s t ev (eq_trans (f_equal (@memory_globals _)Ft) Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
apply(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(bal_inv_data o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj (operand_binding_buffer s u key _ [] ev 1 Price Ms Fr (proj1(proj1 LF)) Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma bal_access_step_reads {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(reader_heap s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start (fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;unfold gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]]].
2:{ destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
apply(buffer_data_transfer s t ev);rewrite(f_equal (@memory_globals _)Ft:memory_globals t=memory_globals z).
unfold memory_globals;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma bal_reader_step_reads {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(reader_heap s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start (fun u=>meter_cells s u ev) f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;unfold gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]]].
2:{ destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
apply(buffer_data_transfer s t ev);rewrite(f_equal (@memory_globals _)Ft:memory_globals t=memory_globals z).
unfold memory_globals;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key f es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma bal_mask_buffer_step {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(meter_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(binding_heap s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:meter_cells s z ev).
{ apply(meter_operand s z ev Fr);exact(proj2(operand_words s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(operand_binding_buffer s u key _ es ev 0 Price Ms Fr (proj1(proj1 LF)) Bind)|];split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End Qz1eff.
