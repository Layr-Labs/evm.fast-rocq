From Candidate Require Import ProofBatch0076 ProofBatch0126 ProofBatch0007 ProofBatch0001 ProofBatch0073 ProofBatch0051 ProofBatch0067 ProofBatch0059 ProofBatch0004 ProofBatch0024 ProofBatch0000 ProofBatch0034 ProofBatch0038 ProofBatch0040 ProofBatch0044 ProofBatch0002 ProofBatch0010 ProofBatch0003 ProofBatch0025 ProofBatch0014 ProofBatch0058 ProofBatch0006 ProofBatch0011 ProofBatch0028 ProofBatch0027 ProofBatch0021 ProofBatch0032 ProofBatch0039 ProofBatch0077 ProofBatch0029 ProofBatch0050 ProofBatch0049 ProofBatch0041 ProofBatch0054 ProofBatch0086 ProofBatch0085 ProofBatch0036 ProofBatch0023 ProofBatch0043 ProofBatch0063 ProofBatch0070 ProofBatch0078 ProofBatch0060 ProofBatch0052 ProofBatch0030 ProofBatch0056 ProofBatch0097 ProofBatch0053 ProofBatch0055 ProofBatch0022 ProofBatch0012 ProofBatch0048 ProofBatch0075 ProofBatch0062 ProofBatch0071 ProofBatch0107 ProofBatch0066 ProofBatch0042 ProofBatch0118 ProofBatch0087 ProofBatch0064 ProofBatch0096 ProofBatch0069 ProofBatch0072 ProofBatch0088 ProofBatch0013 ProofBatch0057 ProofBatch0124 ProofBatch0083 ProofBatch0089 ProofBatch0104 ProofBatch0092 ProofBatch0045 ProofBatch0074 ProofBatch0111 ProofBatch0103 ProofBatch0123 ProofBatch0094 ProofBatch0061 ProofBatch0115 ProofBatch0114 ProofBatch0105 ProofBatch0093 ProofBatch0113 ProofBatch0065 ProofBatch0035 ProofBatch0106 ProofBatch0031 ProofBatch0046 ProofBatch0100 ProofBatch0122 ProofBatch0121 ProofBatch0125 ProofBatch0091 ProofBatch0082 ProofBatch0095 ProofBatch0080 ProofBatch0068 ProofBatch0090 ProofBatch0099 ProofBatch0084 ProofBatch0081 ProofBatch0120 ProofBatch0098 ProofBatch0101 ProofBatch0119 ProofBatch0108.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.

Module Qz3200.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz31ff Qz31fe Qz1dc9 Qz76f Qz77d Qz1d7b Qz1d7a Qz1019 Qz32a Qz4f9 Qz16.
Local Example tail_after_access:collect_sites access_array_store after_listed_rows=[].
Proof. reflexivity. Qed.
Local Example address_stores:collect_sites access_array_store descriptor_tail=[first_address_store;listed_address_store].
Proof. reflexivity. Qed.
Local Lemma copy_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach address_output_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite address_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(scalar_copy_destination en v (Var Local(strlit "al_addrs")) _ array M A Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);pose proof(mapped_preserved _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(listed_store_cursor _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact A]].
+ exists 0;split;[apply bind_same|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ access_array_store Tail eq_refl)as InTail.
rewrite tail_after_access in InTail;contradiction.
Qed.
Theorem access_stores_frame {F}(rows v:state 64 F)top frame p:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows descriptor_tail v ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->access_array_store p=true ->
lexical_frame descriptor_tail v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ Visit Mark)as Both;rewrite address_stores in Both.
destruct Both as[<-|[<-|[]]].
- exact(first_access_store_frame rows v top frame _ M H Cap Path Cells u z r Visit E Good Held).
- destruct(access_store_base rows v u top _ M H Cap Path Visit Mark)as(hp & Base & Low & High).
destruct ProofBatch0126.Qz31ff.access_binding as(args & Cut & Keep).
destruct(binding_before_sites_sound _ _ _ _ v u _ Cut Visit Mark)as(mid & Before & Rest).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
set(en:=set_var (strlit "al_addrs") val(set_locals(locals mid)last)) in *.
assert(A:has_word en(strlit "al_addrs")hp)by(unfold has_word in *;rewrite <-(lreach_lkeep _ _ _ _ _ Keep Tail);exact Base).
assert(Mm:mapped mid)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))))).
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
change(lreach address_output_builder en listed_address_store u)in Tail.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(copy_store_destination en u hp a Me A ltac:(lia) Tail)as(dst & V & Bound).
exact(proj2(proj2(mapped_store_effect_before u z listed_address_slot _ dst a r
(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ Tail)) V ltac:(lia) E))).
Qed.
End Qz3200.

Module Qz3201.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz3200 Qz31fe Qzbf1 Qz2ef Qz55 Qz56.
Definition small_division_tail:=match function_body guestFn_udiv_small5 with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma division_by_five_frame {F}(s t:state 64 F)x ret:code s=guest_table ->has_word s(strlit "x")x ->
evaluate(function_body guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros C X E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(udiv_nonzero_frame en z v x (n2w 5) C eq_refl eq_refl ltac:(discriminate) Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound small_division_tail eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail)as R end.
exact(f_equal (@fst _ _) (eq_trans R D)).
Qed.
End Qz3201.

Module Qz3202.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz3200 Qz31fe Qz3201 Qzc59 Qz876 Qz1255 Qz121e Qz1256 Qz625 Qz333 Qz2ac Qz624 Qz105f.
Local Example transaction_output_observer:
forallb(cut_entry alloc_output_mark process_body_mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark process_body_mark before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark process_body_mark before_block_output tx_body=false /\
forallb(excluded_entry process_body_mark Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site process_body_mark Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry process_body_mark clear_family)(functions guestAst)=true /\excludes_site process_body_mark clear_family clear_output=true /\
process_body_mark output_init=false /\process_body_mark(Seq clear_output output_tail)=false /\process_body_mark tx_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz3202.

Module Qz3203.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz1d93 Qze6 Qzbf1 Qz2ef Qz32a.

Import Qz1255 Qz3200 Qz3201 Qz1d94 Qz31fe Qz3202 Qz18e0 Qz1256 Qz625 Qz624 Qz419 Qz15cd Qz15e2 Qz1014 Qz19cb Qz414 Qz9.




Definition creation_args:list(exp 64):=[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(increment(strlit "sa")(n2w 0));Const(n2w 1)];Var Local(strlit "ct")].
End Qz3203.

Module Qz3204.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz10a4 Qzdd1 Qz109e Qz1d7a Qz32a.
Inductive account_edit:=credit_balance|replace_balance|bump_nonce|clear_account.
Definition edit_function k:=match k with credit_balance=>guestFn_create_ether|replace_balance=>guestFn_set_account_balance|
bump_nonce=>guestFn_increment_nonce|clear_account=>guestFn_clear_account_preserving_balance end.
Definition edit_body k:=function_body(edit_function k).
Definition copied_field(p:prog 64):=match p with Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=strlit "a") &&(w2n off<=?48)|_=>false end.
Definition copied_scope(p:prog 64):=match p with
|Seq(Call _ f _) _=>bool_decide(f=strlit "acct_copy")|_=>false end.
Definition copy_cut k:=binding_before_sites copied_scope copied_field(edit_body k).
Definition copy_after k:=match copy_cut k with Some(Seq _ b)=>b|_=>Skip end.
Local Example edits_checked:forall k,copy_cut k=Some(Seq account_copy_call(copy_after k)) /\
keeps_local(strlit "a")(copy_after k)&&nobind(strlit "a")(copy_after k)=true.
Proof. destruct k;split;reflexivity. Qed.






Definition edit_name k:=match k with credit_balance=>strlit "create_ether"|replace_balance=>strlit "set_account_balance"|
bump_nonce=>strlit "increment_nonce"|clear_account=>strlit "clear_account_preserving_balance" end.
Definition edit_backend f:=existsb(fun k=>bool_decide(f=k))(map strlit["destroy_storage";"get_account";"modify_state_commit"]).
Definition edit_calls f:=edit_backend f ||bool_decide(f=strlit "acct_copy") ||returning_memory_reader 4 f.
End Qz3204.

Module Qz3205.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz10a4 Qzdd1 Qz109e Qz1d7a Qz32a.
Import Qz3203 Qz3204 Qz193d Qz193c Qz31fe.
Import Qz121e Qz625 Qz624 Qz3202 Qz1255 Qz1256.
Import Qz16a Qzfe0 Qz6ac Qz105f.
Local Abbreviation code_body:=(function_body guestFn_get_code).
Definition code_table_writer f:=bool_decide(f=strlit "htab_set").






Local Abbreviation txcheck:=(function_body guestFn_check_transaction).
Definition lookup_table_frames {F} root (start:state 64 F) frame:=
lexical_frame_calls root start(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "get_account")) /\
(forall site u args body ls rt,lreach root start site u ->calls_here site(strlit "get_code")args ->
Qz81.entry_call u(strlit "get_code")args body ls rt ->
lexical_frame_calls body(set_locals ls(dec_clock u))(fun st=>holds frame(memory st))code_table_writer).
End Qz3205.

Module Qz3206.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz10a4 Qzdd1 Qz109e Qz1d7a Qz32a.
Import Qz3203 Qz3204 Qz193d Qz193c Qz31fe.
Import Qz121e Qz625 Qz624 Qz3202 Qz1255 Qz1256.
Import Qz16a Qz6ac Qz105f.
Import Qz3205 Qzfe0 Qzfdf Qz18e0 Qzcfc Qz3de.
Local Abbreviation acct:=(function_body guestFn_get_account).
Import Qzfe2.
Definition commit_name f:=bool_decide(f=strlit "modify_state_commit")||bool_decide(f=strlit "destroy_storage").
Definition commit_body p:=p=function_body guestFn_destroy_storage \/p=function_body guestFn_modify_state_commit.
End Qz3206.

Module Qz3207.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.
Import Qz31fe Qz2ef.
Import Qz32a Qzef Qz414 Qz697 Qz416 Qz7 Qz1f Qz18e0 Qz876.
Definition digest_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "keccak256")|_=>false end.


Definition hash_cut:=binding_before_sites(bind_key(strlit "txh"))digest_site descriptor_tail.
Definition hash_tail:=match hash_cut with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qz3207.

Module Qz3208.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2ef Qzc5b Qz1c3 Qz3 Qz450 Qz44f Qz4a Qz23 Qz378 Qz41a Qz1454 Qz18 Qz1255 Qz18e0 Qzfdf Qz2ac Qz5d5 Qz31fe Qze1 Qz81 Qz1443 Qze3 Qz5 Qz1010 Qz1e Qz159 Qz3206 Qz3203 Qz3202 Qzbb4 Qz3207 Qz1d94 Qz173 Qz193a Qz3201 Qz4f.
Open Scope N_scope.




Definition receipt_writers f:=existsb(fun k=>bool_decide(f=k))(map strlit
["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"htab_set";
"keccak256";"process_message_call";"recover_sender_with_chain_id"]).










Local Opaque evaluate guest_table guestAst.
End Qz3208.

Module Qz3209.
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
Import Parameters.
Import Qzd4 Qz3 Qz1 Qz14e Qz14b Qz85d Qz158 Qz4a Qz378 Qzdaf Qzeb3 Qz18 Qz2ac Qz81 Qz2313 Qzefe Qz675 Qze97 Qz5 Qz670 Qzc08 Qz159 Qzc06 Qz4f.
Import Qz31f Qz649 Qze1 Qz173 Qz31e Qz318 Qze3.
Import Qze9b Qzd5d Qzd57 Qzd4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.




Definition edit_member {F}(en:state 64 F)x r:=
exists hp owns items,heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\
reusable_instance_group en hp owns items /\List.In r items /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
exists b len,owns b len /\contained_word b len x.
End Qz3209.

Module Qz320a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz874 Qzd4 Qz3 Qz1 Qz318 Qz8c Qz31f Qze78 Qzef Qz54 Qze1 Qz31e Qz81 Qz5 Qz173.
Import Qz329.

Import Qz3204 Qz649 Qz6aa Qz8c5 Qz6a5 Qz3209.
Open Scope N_scope.
Local Abbreviation setter := (function_body guestFn_htab_set).

Definition edit_source (xs:list(exp 64)):bool:=
match xs with
|panLang.Load One(Op asm.Add[Var Global g;Const off])::_ =>
(bool_decide(g=strlit "ts")&&(bool_decide(off=n2w 8)||bool_decide(off=n2w 24)))||
(bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))
|Var Local name::_=>bool_decide(name=strlit "t")
|_=>false end.
Definition bad_edit_site(p:prog 64):bool:=
match p with Call _ f xs|DecCall _ _ f xs _=>named_setter f&&negb(edit_source xs)
|_=>false end.
Definition edit_tree:=Eval vm_compute in call_closure 5000 [](map edit_name [credit_balance;replace_balance;bump_nonce;clear_account]).
Definition edit_child f:=existsb(fun k=>bool_decide(k=f))edit_tree.


Local Opaque evaluate guestAst guest_table.
End Qz320a.

Module Qz320b.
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
Import Parameters.
Import Qzd4 Qz3 Qz1 Qz14e Qz14b Qz85d Qz158 Qz4a Qz378 Qzdaf Qzeb3 Qz18 Qz2ac Qz81 Qz2313 Qzefe Qz675 Qze97 Qz5 Qz670 Qzc08 Qz159 Qzc06 Qz4f.
Import Qz31f Qz649 Qze1 Qz173 Qz31e Qz318 Qze3.
Import Qzd5d Qzd57 Qzd4f.
Import Qz3209 Qz320a Qzd60 Qzc0c Qzd64 Qzd65 Qz8c5 Qz6aa Qz6a5 Qzd5e Qzd62 Qz3204.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition edit_tables {F}(en:state 64 F)(x:word 64):=
exists bs pl rows n bo arr tx log builder,
((88<=w2n x /\w2n x+8<=w2n bs) \/ (w2n bo<=w2n x /\w2n x+8<=w2n bo+72)) /\
(active_block_transaction_tables en bs pl rows n bo arr tx log builder \/
exists msg fence first,runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first).
End Qz320b.

Module Qz320c.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qz8f2.
Import Qzfe0 Qz1c3 Qzce7.
Local Transparent guest_table.
End Qz320c.

Module Qz320d.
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
Import Parameters.
Import Qz874 Qz1d81 Qz105f Qz6aa Qz3 Qz1 Qz320b Qz320a Qz378 Qz18 Qz649 Qz2ac Qze1 Qz31e Qz81 Qzefe Qz5 Qzc08 Qz1010 Qz6a5 Qz3206 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation setter:=(function_body guestFn_htab_set).




Definition getter_tables {F}(s:state 64 F)x:=
forall en t rv,reached getter s setter en ->
evaluate(setter,en)=(Some(panSem.Return rv),t) ->edit_tables en x.




Definition getter_sites {F} root(s:state 64 F)x:=
forall site u args body ls rt,lreach root s site u ->
calls_here site(strlit "get_account")args ->
Qz81.entry_call u(strlit "get_account")args body ls rt ->
getter_tables(set_locals ls(dec_clock u))x.
End Qz320d.

Module Qz320e.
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
Import Parameters.
Import SourceSemantics.
Import Qz105f Qz1c3 Qz1083 Qz3 Qz624 Qz320b Qz378 Qz1454 Qz18 Qz649 Qz320c Qzfe0 Qz2ac Qze1 Qz31e Qz81 Qz320d Qzefe Qze3 Qz5 Qzc08 Qz1010 Qz1e Qz159 Qz3206 Qz3205 Qzbb4 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation code_body:=(function_body guestFn_get_code).
Local Abbreviation check_body:=(function_body guestFn_check_transaction).

Definition check_tables {F}(s:state 64 F)x:=
forall en t rv,reached check_body s setter en ->
evaluate(setter,en)=(Some(panSem.Return rv),t) ->edit_tables en x.







Definition check_sites {F}(v:state 64 F)x:=
forall site u args body ls rt,lreach descriptor_tail v site u ->
calls_here site(strlit "check_transaction")args ->
Qz81.entry_call u(strlit "check_transaction")args body ls rt ->
check_tables(set_locals ls(dec_clock u))x.
End Qz320e.

Module Qz320f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz105f Qz121e Qzc5b Qz1c3 Qz1 Qz624 Qz450 Qz44f Qz4a Qz23 Qz378 Qz625 Qz1454 Qz18 Qz186f Qz67 Qz1255 Qz9 Qz1256 Qzfdf Qz2ac Qz5d5 Qze1 Qz11c7 Qz31e Qz81 Qz3208 Qz419 Qz15e2 Qze3 Qz5 Qz15cd Qzd2a Qz1010 Qz1e Qz159 Qz3202 Qzbb4 Qzc59 Qz1d94 Qz173 Qz1014 Qz4f.
Import Qz320e Qz1631 Qz3206.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Example transaction_digit_check : digit_observer_checked process_body_mark=true.
Proof. vm_compute; reflexivity. Qed.








Definition warm_or_message f:=bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "process_message_call").
End Qz320f.

Module Qz3210.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz16e Qz2e9 Qz1c3 Qz142c Qz1623 Qzb04 Qz17c Qz15e9 Qz450 Qz19cc Qz44f Qzfc Qz23 Qz31b Qz625 Qz281d Qze0 Qz18 Qze78 Qz1255 Qz1de5 Qz15e5 Qz1de2 Qz1256 Qz2ac Qz5d5 Qz13a3 Qze1 Qz11c7 Qz8c7 Qz81 Qz55 Qz320f Qz15e2 Qze3 Qz5 Qz15cd Qzd2a Qz1e Qz161d Qz159 Qz3202 Qzc59 Qz173 Qz1014.
Open Scope N_scope.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").
Local Definition recovery_part:=before_mark price(transaction_after_fresh false).
Local Definition recovery_calls:=Eval vm_compute in fwd_iter 22(Qze78.callees recovery_part).
Local Definition recovery_member f:=List.existsb(fun g=>bool_decide(f=g))recovery_calls.
Lemma recovery_world_check:
List.forallb(Qz17c.entry_ok (strlit "ws") recovery_member)(functions guestAst)=true /\
keeps_key (strlit "ws") recovery_member recovery_part=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Theorem recovery_cache_words input ctxt s0 k pre m p lower world:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
lower<=clock p ->caller_path price admission_binding p(transaction_after_fresh false)m ->
w2n sponge_frontier<=w2n world ->digit_workspace_before start world ->
FLOOKUP(globals p)(strlit "ws")=FLOOKUP(globals m)(strlit "ws") /\
forall alloc key,caller_path mark sender_allocation alloc(transaction_after_fresh false)m ->
heap_ptr_at alloc key ->forall a,w2n world<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P Root Fresh Cut Path SB Dig.
assert(Step:reached tx_body pre(transaction_after_fresh false)m).
{ rewrite tx_body_split;eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct ProofBatch0086.Qz1de5.admission_prefix_checks as(First & Slots & Read).
destruct(split_caller_path mark price _ _ _ _ _ Path First)as(alloc & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_trans _ _ _ _ _ _ At A)as Ra.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(cut_binding_edge price admission_binding p alloc (strlit "sender") One (strlit "alloc") [Const(n2w 24)] sender_body eq_refl Tail)
as(pc & ls & rt & v & z & _ & _ & Edge & Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(sender_key_binding _ _ (path_mapped _ _ _ _ M Ra) Edge
(fun hp=>sender_allocation_heap start alloc lower hp M Base U P Ra ltac:(lia)))as(key & hp & Hkey & Hptr & Sender & Al & Ah & Space & Mem & G).
pose proof(spine_slot_sound _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(seq_prefix_step _ _ _ _ _ _ Body eq_refl)as(post & Run & End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached Qz1e.entry_call start after_sender_recovery post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(before_mark_state _ _ _ _ _ End)as(last & Before & Data).
assert(Env:@read_env HostMemory.HostMemory ProofBatch0086.Qz1de5.validation)by(intros f F;unfold ProofBatch0086.Qz1de5.validation in F;apply bool_decide_spec in F;subst;exact validation_read_only).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(read_only_sound _ Env _ Read _ _ _ (proj1 Mp) Before)as Kept.
pose proof(reached_trans _ _ _ _ _ _ Post E)as Rp.

split.
- destruct(before_mark_state _ _ _ _ _ Path)as(zDone & RunZ & Same).
rewrite <-(f_equal snd Same:globals zDone=globals p).
exact(run_keeps_key _ _ (proj1 recovery_world_check)(recovery_part,m) (path_code _ _ (proj1 M) _ _ At)
(proj2 recovery_world_check) _ zDone RunZ).
- intros al w ToAlloc Ptr x Low EndX.
pose proof(caller_path_deterministic _ _ _ _ _ _ Head ToAlloc)as ->.
unfold heap_ptr_at in Ptr;rewrite Hkey in Ptr;injection Ptr as <-.
destruct(reached_digit_workspace start pre process_body_mark tx_body M Base (declared_workspace_zero _ _ D)
Qz320f.transaction_digit_check eq_refl Root)as(digits & W & Bind & _).
destruct(observed_block_allocation _ _ start pre lower Qz3202.transaction_output_observer M Base U P
Root ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(path_clock_bound _ _ _ _ Step);lia))
as(other & init & Bo & Init & Ptr0 & To).
destruct(output_record_digit_workspace start init output_init M Base (declared_workspace_zero _ _ D) eq_refl Init)
as(ws & Stable & _).
rewrite(Stable _ _ To)in Bind;injection Bind as <-.
specialize(Dig ws W).
rewrite(f_equal fst (eq_trans(eq_sym Data)Kept):memory p=memory post).
lazymatch type of Rb with reached _ _ _ ?st =>
destruct(returning_initialized_sender_keeps_older_word start st post lower hp key x ws M Base U P Rb Run
ltac:(pose proof(path_clock_bound _ _ _ _ E);lia) Sender Hptr ltac:(lia) ltac:(lia) EndX ltac:(lia)
(fun q v V=>Stable _ _ (reached_trans _ _ _ _ _ _ To (reached_trans _ _ _ _ _ _ Step
(reached_trans _ _ _ _ _ _ A (reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge) V))))))as(_ & Same)
end.
rewrite Same,Mem;reflexivity.
Qed.
End Qz3210.

Module Qz3211.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qzd64 Qz1621 Qz8b7 Qzd4 Qz1393 Qz784 Qz1655 Qz44f Qz4a Qze0 Qz18 Qz2d9b Qz1e07 Qz5d5 Qz13a3 Qz8c7 Qz81 Qz1652 Qz5 Qz1e Qz6a5 Qz159 Qz129f Qz173 Qz8c5 Qz1615 Qz22e7.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Definition admission_heap {F}(e:state 64 F):=
forall tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
forall h,heap_ptr_at e h ->w2n tx+72<=w2n h.

Lemma admission_heap_at_environment input ctxt s0 k first pre m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body pre ->
evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n sponge_frontier<=w2n pl ->w2n ws+8<=w2n bs ->
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws) pre ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
admission_heap e.
Proof.
intros D start U P At Fresh ToE Time Mf Catalog Receipt Seed Sp Low Initial Ptr Gap.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws(fun c=>c=ws)
D U P At Fresh ToE Time Mf Catalog Receipt Seed Sp(ex_intro _ ws eq_refl)ltac:(intros c ->;exact Low)
Initial Ptr Gap ws eq_refl)
as(tx & log & buf & dir & floor & key & storage & _ & _ & _ & _ & _ & _ & _ & _ & _ & Layout & _).
destruct Layout as((hp & os & fs & Hp & _ & _ & _ & Bound & _ & Ts & _) & _).
intros t Name h H;rewrite Ts in Name;injection Name as <-.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-;exact Bound.
Qed.

Lemma admission_fields_from_site {F}(e site:state 64 F)bs tx:
warming_state_frame e site ->admission_heap e ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
w2n sponge_frontier<=w2n tx ->FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->caller_table_links site ->
transaction_fields_after_record e tx /\(forall h,heap_ptr_at e h ->w2n tx+72<=w2n h).
Proof.
intros ((hp & top & Ptr & _) & _ & _ & _ & Keys) Heap Mem Floor Bs Ts Links.
pose proof(proj1(Links bs tx Bs Ts))as Fields.
rewrite (Keys _ (or_introl eq_refl)) in Ts.
specialize(Heap tx Ts);split;[|exact Heap].
intros spec tab I Slot;apply(Fields spec tab I).
assert(Fit:record_offset spec+8<=72).
{ cbn[tx_rows List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
specialize(Heap hp Ptr).
unfold gas_cell;rewrite(Mem hp _ Ptr);[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia..].
Qed.
End Qz3211.

Module Qz3212.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd65 Qzd4 Qz1e6f Qze48 Qz1471 Qz158 Qz1664 Qz184e Qzd52 Qz1524 Qzdcb Qz1551 Qz184 Qzc0c Qz1683 Qze97 Qz1844 Qzc08 Qz6a5 Qzd60 Qz8c5 Qz1e5d.
Open Scope N_scope.

Lemma cold_storage_count {F}(s:state 64 F)hp r:
instance_ready s hp r -> root_known_empty s(table_address r) ->
leaf_table_slot s(table_address r)24(n2w 0).
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Shape) Zero.
destruct Shape as[(Lay & _)|(pos & next & (_ & root & live & tag & (Tree & _) & Range) & _)].
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _);exact Count.
- destruct Tree as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Alive & _) & _).
unfold root_known_empty in Zero;rewrite Zero in Root;injection Root as <-.
pose proof(Range _ Alive)as B;change(0<0<w2n next)in B;lia.
Qed.

Lemma owner_not_storage {F}(s:state 64 F)tx fresh address tab off:
List.Forall2(represents_block_row s tx)tx_rows fresh ->
List.NoDup(map table_address fresh) ->
gas_cell s tx 32=Word address ->List.In off[16;48;64] ->gas_cell s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a /\record_offset a=off /\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[]]]];[exists 1%nat,(Build_record_table 16 20 24 32)
|exists 5%nat,(Build_record_table 48 32 32 8)|exists 7%nat,(Build_record_table 64 52 56 8)];
repeat split;discriminate. }
destruct Row as(i & a & A & <- & Diff).
destruct(bound_row_nth _ _ _ i a Tr A)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8) Tr eq_refl)as(v & V & (_ & Sv) & _).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.

Definition owner_journal {F}(s:state 64 F)tx log:=
owner_hist s tx log /\exists rn,FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
journal_targets s log(w2n rn)(fun tab _=>exists off,List.In off[16;48;64] /\leaf_table_slot s tx off tab).

Theorem cold_storage_rows {F}(s:state 64 F)bs pl rows count bo arr tx log builder msg fence first:
active_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->storage_before s tx fence ->owner_journal s tx log ->
exists address,floored_rows s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)[].
Proof.
intros Active Base LogBound (Journal & Cap) (address & _ & (_ & Addr) & EmptyRoot & Low & _)
(History & rn & Count & Limit & Targets).
destruct Active as(hp & old & fresh & warm & Ptr & Al & Lim & Bs & Tx & Fence & Msg & Bound & BsName & Ts & Bl & Tr & Wa & Group & ND & Bounds).
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & Slot & Width & Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(leaf_table_slot s tx 32(table_address outer))in Slot.
assert(address=table_address outer)by(rewrite (proj2 Slot)in Addr;now injection Addr);subst address.

assert(Zero:leaf_table_slot s(table_address outer)24(n2w 0))
by exact(cold_storage_count s hp outer (proj1(proj1 Group outer I)) EmptyRoot).
assert(Address:w2n log+journal_bytes<=w2n(table_address outer))by lia.
destruct(empty_storage_registry s hp outer (proj1(proj1 Group outer I)) Zero)as(Row & Empty & Terminal).
assert(Dir:transaction_storage_directory s tx hp log (n2w 0) outer []).
{ refine(conj Ts(conj Slot(conj _ (conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r []|intros r q []]. }

assert(NotOuter:forall i,w2n i<w2n rn ->gas_cell s(journal_slot log i)0=Word(table_address outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab & key & val & Cell & _ & _ & off & Member & (_ & At)).
rewrite EqI in Cell;injection Cell as <-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(owner_not_storage s tx fresh _ _ off Tr ND (proj2 Slot) Member At eq_refl). }
exists(table_address outer),[];split;[|apply pointer_floor_nil].
exists rn;refine(conj Count(conj Limit(conj _ (conj _ (conj _ (conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _ (conj eq_refl(conj Dir(conj _ (conj _ _))))));
[lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r []].
- intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & Key & Old & Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(seed_runtime_group s hp _ _ Group)(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _);exact Gr.
- intros p(q & Bad & _);contradiction.
Qed.
End Qz3212.

Module Qz3213.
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
Import Qz2e9 Qz142c Qzd4 Qz17c Qz1edc Qz784 Qz1674 Qz19cc Qz44f Qz4a Qzfc Qzd52 Qzdcb Qz1ba Qze0 Qze78 Qz1e07 Qz13a3 Qz3212 Qz11ae Qzf7 Qz5 Qz670 Qzc08 Qz161d Qz6a5 Qz159 Qz129f Qz8c5.
Open Scope N_scope.

Local Definition warm_cut:=before_mark process_message_binding environment_allocation.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qze78.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma warm_journal_check:
List.forallb(Qz17c.entry_ok journal_key warm_member)(functions guestAst)=true /\
keeps_key journal_key warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Lemma warm_journal_count {F}(e site:state 64 F):
code e=guest_table ->caller_path process_message_binding invoke_message site environment_allocation e ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key.
Proof.
intros C Path;destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(run_keeps_key _ _ (proj1 warm_journal_check)(warm_cut,e) C (proj2 warm_journal_check) _ t Run).
Qed.

Theorem warm_owner_journal {F}(e site:state 64 F)tx log:
code e=guest_table ->caller_path process_message_binding invoke_message site environment_allocation e ->
warming_state_frame e site ->transaction_fields_after_record e tx ->w2n sponge_frontier<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall h,heap_ptr_at e h ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) ->
(forall h,heap_ptr_at e h ->w2n tx+72<=w2n h) ->
owner_journal e tx log ->owner_journal site tx log.
Proof.
intros C Path ((hp & top & Ptr & Last & Grow & Cap) & _ & D & B & _) Fields Low Below Keep Bound
(Old & n & Count & Room & Targets).
specialize(Bound hp Ptr);specialize(Keep hp Ptr).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite(warm_journal_count e site C Path).
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(owner_hist_keep_c e site tx log hp n top n Ptr Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
+ intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & H).
pose proof(reusable_segment_above_address e hp r b len (proj1 T) Seg)as Min.
assert(Floor:w2n tx+72<=w2n(table_address r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields (Build_record_table 16 20 24 32) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 48 32 32 8) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 64 52 56 8) _ ltac:(cbn[tx_rows List.In];tauto) S). }
unfold contained_word in In;apply Keep;lia.
+ intros i off Lt H;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.

(* Both paths start immediately after state_fresh_tx. Use the same
   environment allocation that supplies the older-word frame. *)
Lemma warm_journal_at_call {F}(mid e site:state 64 F)tx log:
code e=guest_table ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid ->
warming_state_frame e site ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
transaction_fields_after_record e tx ->w2n sponge_frontier<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall h,heap_ptr_at e h ->w2n tx+72<=w2n h) ->
owner_journal e tx log ->owner_journal site tx log.
Proof.
intros C ToE Path Frame Mem Fields Low Before Bound Old.
assert(First:first_before environment_mark process_message_binding(transaction_after_fresh false)=Some environment_allocation)
by(vm_compute;reflexivity).
destruct(split_caller_path environment_mark process_message_binding _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Head ToE)as ->.
exact(warm_owner_journal e site tx log C Tail Frame Fields Low Before (fun h H a=>Mem h a H) Bound Old).
Qed.
End Qz3213.

Module Qz3214.
Import Qze1 Qz3211.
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
Import Qz1623 Qz784 Qz44f Qzd52 Qz281d Qze0 Qz18 Qz1e07 Qz13a3 Qz8c7 Qz81 Qz3212 Qz3213 Qzf7 Qz1e Qz159 Qz129f Qz173.
Open Scope N_scope.

Definition admission_route {F}(start site e:state 64 F)lower :=
exists pre mid,reached Qz1e.entry_call start tx_body pre /\
evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) /\
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid /\
caller_path process_message_binding invoke_message site(transaction_after_fresh false)mid /\
lower<=clock e /\admission_heap e /\warming_state_frame e site /\
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
Definition admission_journal {F}(e:state 64 F)tx log :=
transaction_fields_after_record e tx /\(forall h,heap_ptr_at e h ->w2n tx+72<=w2n h) /\
owner_journal e tx log.

Lemma admission_journal_ready {F}(start site e:state 64 F)lower tx log:
mapped start ->admission_route start site e lower ->w2n sponge_frontier<=w2n log ->w2n log+journal_bytes<=w2n tx ->
admission_journal e tx log ->owner_journal site tx log.
Proof.
intros M (pre & mid & Root & Fresh & ToE & Path & Time & _ & Fr & Keep) Low Before (Fields & Bound & Old).
assert(R:reached Qz1e.entry_call start(transaction_after_fresh false)mid).
{ rewrite tx_body_split in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
exact(warm_journal_at_call mid e site tx log
(path_code _ _ (path_code _ _ (proj1 M) _ _ R) _ _ (cut_path_reaches _ _ _ _ _ ToE))
ToE Path Fr Keep Fields Low Before Bound Old).
Qed.
End Qz3214.

Module Qz3215.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3b2 Qz2b5 Qz1 Qz4a Qz2c2 Qz18 Qz139d Qz2347 Qz1e6c Qzf0d Qz5 Qz159 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem payment_collision_links {F}(s t:state 64 F) packet rv bs tx msg fence first owns bytes:
owns packet bytes ->96<=bytes ->mapped s ->has_word s(strlit "out")packet ->
empty_word s ->w2n msg+176<=w2n packet ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(collision_stores,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Owned End M Out Empty AfterMsg Tables Run.
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) collision_stores (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e I;cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes collision_rows s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite frame_slot_offset in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
refine(payment_links_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top
(N.le_refl _) AfterMsg (or_introl Owned) _ _ Domain Byte Same);apply Keys;cbn;tauto.
Qed.
End Qz3215.

Module Qz3216.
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
Import Qz2b5 Qz1 Qz4a Qz18 Qz381 Qz139d Qz2347 Qzd66 Qzf0d Qz5 Qz159 Qzddd Qz22e7 Qz139e Qz1399.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma payment_prefix_links {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
message_tables_owning s bs tx msg fence first owns ->table_heap_frame s t hp stop ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group [H P A Span B T D E Keep].
pose proof Group as(h & _ & _ & _ & Heap & _ & _ & _ & _ & _ & Msg & Bound & _).
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
exact(payment_links_packet s t bs tx msg fence first hp stop owns hp 0
(seed_owned_runtime_tables s bs tx msg fence first owns Group)
H P (proj1 Span) ltac:(lia) (or_intror eq_refl) B T D E (fun a Bound _=>Keep a Bound)).
Qed.

Theorem payment_result_links {F}(s t:state 64 F) packet rv bs tx msg fence first (owns:word 64->N->Prop) bytes:
owns packet bytes ->96<=bytes ->
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Owned End M Out AfterMsg Tables Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
refine(payment_links_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top
(N.le_refl _) AfterMsg (or_introl Owned) _ _ Domain Byte Same);apply Keys;cbn;tauto.
Qed.
End Qz3216.

Module Qz3217.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import Qzd65 Qz22e9 Qz8b7 Qzd4 Qz3 Qz4fd Qz1 Qz1e6d Qzd62 Qz2c2 Qz15bc Qz3de Qz18 Qz382 Qz2ac Qz81 Qz54 Qz3215 Qz3216 Qz1e6c Qz1e6e Qz15c3 Qz15be Qz1d2a Qze3 Qzf0d Qz1e Qz22e7.
Open Scope N_scope.

Import alignment.
Definition sender_aligned {F}(x:state 64 F)msg(base:word 64->N->Prop):=
exists key,gas_cell x msg 16=Word key /\aligned 3 key /\base key 24.

Lemma sender_aligned_keep {F}(x y:state 64 F)msg base:
gas_cell y msg 16=gas_cell x msg 16 ->sender_aligned x msg base ->sender_aligned y msg base.
Proof. intros E (key & Cell & Al);exists key;now rewrite E. Qed.

Import Qz308e.
Definition payment_bag {F}(s:state 64 F) bs pl rows n bo arr tx log buf msg fence first:=
exists world kb X,store_bundle s bs pl rows n bo arr tx log buf msg fence first world kb X.

Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition payment_creation_children msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
((child=function_body guestFn_account_deployable /\seed en packet stop) \/ (child=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached Qz1e.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->registered mid ->caller_table_links en ->sender_aligned en msg base ->
payment_bag en bs pl rows n bo arr tx log buf msg fence first ->
caller_table_links mid /\(child=function_body guestFn_account_deployable ->sender_aligned mid msg base /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first).

Theorem payment_creation_route msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,state_frame t=state_frame s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->empty_word start ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
payment_creation_children msg tx log buf dir floor fence first base watch seed bridge ->
creation_child_layouts_between start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz1e.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,Qz81.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route)) packet stop) ->
sender_aligned route msg base ->payment_bag route bs pl rows n bo arr tx log buf msg fence first ->
(forall a b:state 64 F,state_frame b=state_frame a ->payment_bag a bs pl rows n bo arr tx log buf msg fence first ->payment_bag b bs pl rows n bo arr tx log buf msg fence first) ->registered route ->registered last /\(caller_table_links route ->caller_table_links last) /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Links Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Align Bag0 BagFrame Init.
set(P:=fun s:state 64 F=>registered s /\(caller_table_links route ->caller_table_links s) /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (T & L & W);split;[exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
split;[intro X;exact(caller_table_links_frame u v E (L X))|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|split;[auto|reflexivity]]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached Qz1e.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=function_body guestFn_account_deployable /\seed en packet stop) \/(p=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->
(caller_table_links route ->sender_aligned en msg base /\payment_bag en bs pl rows n bo arr tx log buf msg fence first) ->
(p=function_body guestFn_account_deployable ->bridge mid packet stop /\(caller_table_links route ->sender_aligned mid msg base /\payment_bag mid bs pl rows n bo arr tx log buf msg fence first)) /\P mid).
{ intros p en mid v Kind To Ev T (Reg & L & W) Al.
assert(ChildOrigin:wrapper_packet_origin start lower p en msg packet).
{ destruct Origin as(site & ls & ret & V & E & R & C & N & Hp & Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ At To)))))))). }
destruct(Calls en mid p v packet stop Kind
ChildOrigin
(reached_trans _ _ _ _ _ _ Outer To) Ev T Room Span Before Reg)as(Next & R & K).
pose proof(fun X=>Links en mid p v packet stop Kind ChildOrigin
(reached_trans _ _ _ _ _ _ Outer To) Ev T Room Span Before Reg R (L X) (proj1(Al X))(proj2(Al X)))as Pair.
split;[intro E;split;[exact(Next E)|intro X;exact(proj2(Pair X) E)]|].
split;[exact R|split;[intro X;exact(proj1(Pair X))|]].
intros a A;exact(eq_trans(K a A)(W a A)). }
change(P last).
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out (fun s=>bridge s packet stop /\(caller_table_links route ->sender_aligned s msg base /\payment_bag s bs pl rows n bo arr tx log buf msg fence first)) mid r
(fun u v E H=>conj(FrameBridge u v packet stop E (proj1 H))
(fun X=>conj(sender_aligned_keep u v msg base (f_equal(fun z=>gas_cell z msg 16)E) (proj1(proj2 H X)))(BagFrame u v E (proj2(proj2 H X))))) Ev Good I _ _ _).
+ intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v (or_introl(conj eq_refl (Seed ls rt Enter))) To Ex ltac:(lia) Live (fun _=>conj Align (BagFrame route en eq_refl Bag0)))as(Next & Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(global_word_after _ en z _ (strlit "evm_empty")
(reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ Outer To) Empty) Ex).
+ intros en z v To Ex T Name (Next & Al) Live;exact(proj2(Use _ en z v (or_intror(conj eq_refl(conj(Name msg Msg)Next))) To Ex ltac:(lia) Live Al)).
+ intros en z v To Output E Ex ((Tables & Catalog) & L & W).
destruct(collision_keeps_registered_packet en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output E Room Tables Catalog Ex)
as(T & C & K);split;[exact(conj T C)|split].
* intro X;exact(payment_collision_links en z packet v bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output E Room Tables Ex (L X)).
* intros a A;exact(eq_trans(K a(Before a A))(W a A)).
- intros post To Ex Output ((Tables & Catalog) & L & W).
destruct(wrapper_results_keep_registered_packet post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl)) ltac:(lia)
(path_mapped _ _ _ _ Mr To) Output Room Tables Catalog Ex)as(T & C & K).
split;[exact(conj T C)|split].
* intro X;exact(payment_result_links post last packet _ bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output Room Tables Ex (L X)).
* intros a A;exact(eq_trans(K a(Before a A))(W a A)).
Qed.

End Creation.
End Qz3217.

Module Qz3218.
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
Import Qzd65 Qz1c12 Qz1f0a Qz1c09 Qz1f38 Qz26ec Qz8b7 Qzd4 Qz1e6f Qzd52 Qz22f1 Qz3212 Qz3217 Qzd66 Qzf0d Qz670 Qzc08 Qz8f2 Qz1e5d.
Open Scope N_scope.

Definition creation_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
exists ws item,
cache_record_gaps bs tx msg item /\cache_placed s ws bs /\live_cache s ws item /\
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).

Lemma cold_payment_bag {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first (owns:word 64->N->Prop):
message_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->storage_before s tx fence ->owner_journal s tx log ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Tables Sub Base Key Bound Names Cold Journal (ws & item & Loc & Placed & Cache & Gap & Group).
assert(Active:active_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Tables as(h & o & f & w & Ptr & A & Cap & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & (Ready & Pair) & ND & Bounds).
exists h,o,f,w;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact ND|intros b k R;exact(Bounds b k(Sub b k R))]].
intros r I;destruct(Ready r I)as(R & Ap);split;[exact R|].
intros b len c k B C;exact(Ap b len c k(Sub b len B)C). }
destruct(cold_storage_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Base Bound Names Cold Journal)
as(address & Rows).
pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Room & _).
assert(Apart:cache_key_apart ws item bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Loc b len Seg)as([Low|High] & _);lia. }
(* The key parameter reserves 32 bytes. The entire block key workspace
    is already separate, including after cache relocation. *)
exists ws,(block_key_address bs),(fun _ _=>False);split.
- exact(runtime_subset s bs tx msg fence first _ _ Group (fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _ (conj Rows _))))).
+ refine(cache_owned_return s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold segment_apart in *;lia.
+ intros b len Bad;contradiction.
+ intros q Bad;contradiction.
Qed.
End Qz3218.

Module Qz3219.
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
Import Qzd65 Qzc09 Qz8b7 Qzd5e Qz15c7 Qzd5d Qzd66 Qzf0d Qzc08 Qz10e4 Qz19d1.
Open Scope N_scope.

(* The witness cache may have grown in earlier transactions. Only its
   upper endpoint matters for separation from the new warm tables. *)
Lemma message_reserve_extra {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns extra pl0 rows0 n0 bo0 arr0 buf0:
ordinary_mark_layout bs pl0 rows0 n0 bo0 arr0 tx log buf0 extra s ->
(forall b len,extra b len ->w2n b+len<=w2n msg) ->
message_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
warmed_message_tables s msg fence first ->
runtime_tables_owning s bs tx msg fence first (fun b len=>
message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len).
Proof.
intros ((hp0 & o & f & H0 & _ & _ & _ & _ & _ & _ & B0 & T0 & _ & Old & _) & Ext & Apart) End (hp & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & Bs & Ts &
Bl & Tx & W & Group & ND & Bounds) Sub (h & wm & _ & _ & _ & _ & _ & _ & B & G & _ & Floor).
assert(Eq:warm=wm).
{ refine(bound_instance_list_unique s hp h msg _ warm wm W B _ _).
- intros r I;exact(proj1(proj1 Group r (in_or_app _ _ _ (or_intror I)))).
- intros r I;exact(proj1(proj1 G r I)). }
subst wm.
(* Bound table slots identify the same instances even when the
    caller uses different payload and builder reservations. *)
assert(EO:old=o).
{ refine(bound_instance_list_unique s hp hp0 bs _ old o Bl B0 _ _).
- intros r I;exact(proj1(proj1 Group r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- intros r I;exact(proj1(proj1 Old r (in_or_app _ _ _ (or_introl I)))). }
assert(EF:fresh=f).
{ refine(bound_instance_list_unique s hp hp0 tx _ fresh f Tx T0 _ _).
- intros r I;exact(proj1(proj1 Group r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- intros r I;exact(proj1(proj1 Old r (in_or_app _ _ _ (or_intror I)))). }
subst o f.
apply seed_owned_runtime_tables.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(Ready & Away).
split;[exact Ready|].
intros b len c k [R|X] Seg;[exact(Away b len c k(Sub b len R)Seg)|].
apply in_app_or in I as[L|R];[exact(Apart hp0 old fresh H0 B0 T0 Old r L b len c k X Seg)|].
specialize(Floor r R);specialize(End b len X).
pose proof(proj1(instance_span s hp r c k Ready Seg));left;lia.
- intros b len [I|X];[exact(Bounds b len(Sub b len I))|exact(Ext hp H b len X)].
Qed.
End Qz3219.

Module Qz321a.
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
Import HostMemory.
Import Qzd65 Qzddb Qz1c09 Qz1f38 Qz26d6 Qz2e9 Qz8b7 Qz142c Qz1623 Qz17c Qz784 Qz19cc Qz44f Qzfc Qzd52 Qz281d Qze0 Qz18 Qze78 Qz15c7 Qz15c8 Qz1390 Qz13a3 Qze1 Qz81 Qz3214 Qz3218 Qz3219 Qzd66 Qzf7 Qz5 Qz670 Qzc08 Qz1e Qz161d Qz8f2 Qz159 Qz19d1 Qzc0d.
Open Scope N_scope.
Local Definition warm_cut:=before_mark process_message_binding environment_allocation.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qze78.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma warm_world_check:
List.forallb(Qz17c.entry_ok (strlit "ws") warm_member)(functions guestAst)=true /\
keeps_key (strlit "ws") warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Lemma warm_world_count {F}(e site:state 64 F):
code e=guest_table ->caller_path process_message_binding invoke_message site environment_allocation e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(run_keeps_key _ _ (proj1 warm_world_check)(warm_cut,e) C (proj2 warm_world_check) _ t Run).
Qed.

Definition admission_cache {F}(e:state 64 F)bs pl rows n bo arr tx log buf:=
exists world item,w2n sponge_frontier<=w2n world /\witness_storage_cache e tx world item /\
cache_placed e world bs /\
(forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\segment_apart log journal_bytes c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)e.

Lemma admission_cache_ready {F}(start site e:state 64 F)lower bs pl rows n bo arr tx log buf msg fence first owns pl0 rows0 n0 bo0 arr0 buf0:
mapped start ->admission_route start site e lower ->w2n sponge_frontier<=w2n bs ->
message_tables_owning site bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
warmed_message_tables site msg fence first ->
admission_cache e bs pl0 rows0 n0 bo0 arr0 tx log buf0 ->
creation_cache site bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M (pre & mid & Root & Fresh & ToE & Path & Time & Heap & Fr & Keep) Base Tables Sub Warm
(world & item & Low & Cache & Place & Gap & Layout).
assert(R:reached Qz1e.entry_call start(transaction_after_fresh false)mid).
{ rewrite tx_body_split in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
pose proof(path_code _ _ (path_code _ _ (proj1 M) _ _ R) _ _ (cut_path_reaches _ _ _ _ _ ToE))as Code.
assert(First:first_before environment_mark process_message_binding(transaction_after_fresh false)=Some environment_allocation)
by(vm_compute;reflexivity).
destruct(split_caller_path environment_mark process_message_binding _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Head ToE)as ->.
destruct Fr as((h & t & H & T & Growth) & _ & Dom & Byte & Globals).
pose proof Tables as(top & _ & _ & _ & Ptr & Al & Cap & _ & TF & FM & _ & _ & _ & Ts & _).
unfold heap_ptr_at in T;rewrite Ptr in T;injection T as <-.
pose proof(Globals (strlit "ts")(or_introl eq_refl))as Gt.
specialize(Heap tx ltac:(now rewrite <-Gt) h H).
assert(Before:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low).
pose proof(cache_regions_fit e tx world item Before Cache)as Fit.
specialize Keep with (h:=h).
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a).
{ intros a L U;exact(Keep a H ltac:(lia) U). }
exists world,item;split;[|split;[|split;[|split]]].
- intros c k S;pose proof(Fit c k(or_intror S))as(_ & _ & B).
split;[exact(proj1(Gap c k S))|split;right;lia].
- apply(placed_cache_frame e site tx world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- exists top;refine(conj Ptr(conj Al(conj Cap(conj Before _)))).
refine(cache_regions_frame e site tx top world item Cache ltac:(lia) (warm_world_count e site Code Tail) Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_ & _ & B).
apply(Keep a H);unfold contained_word in Cell;[|lia].
destruct Seg as[(-> & _)|S];[lia|].
destruct Cache as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ S);lia.
- intros c k S;exact(proj1(proj2(Gap c k S))).
- refine(message_reserve_extra site bs pl rows n bo arr tx log buf msg fence first owns(cache_regions world item) pl0 rows0 n0 bo0 arr0 buf0
_ _ Tables Sub Warm).
+ refine(ordinary_mark_layout_older e site bs pl0 rows0 n0 bo0 arr0 tx log buf0 _ h top Layout _ H Ptr (proj1 Growth) Dom Byte Old).
exact(active_table_frame e site bs pl0 rows0 n0 bo0 arr0 tx log _ h top (proj1 Layout) H Ptr Al Growth
(Globals _ (or_intror(or_introl eq_refl))) Gt Dom Byte Old).
+ intros b len S;pose proof(Fit b len S)as(_ & _ & B);lia.
Qed.
End Qz321a.

Module Qz321b.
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
Import HostMemory.
Import SourceSemantics.
Import Qz1c09 Qz1f38 Qzd4 Qz44f Qzd52 Qz15c7 Qzd5d Qz321a Qz670 Qzc08 Qz8f2 Qz159 Qzc0d.
Open Scope N_scope.

(* The ordinary sender traversal only accepts reservations at or above bs.
   The old prefix is already protected by every active table group. *)
Lemma reserve_high_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item regions:
w2n sponge_frontier<=w2n world ->witness_storage_cache s tx world item ->
cache_placed s world bs ->
(forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\segment_apart log journal_bytes c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
(forall c k,instance_segments item c k ->w2n(block_key_address bs)+64<=w2n c ->regions c k) ->
admission_cache s bs pl rows n bo arr tx log buf.
Proof.
intros Low Cache Placed Gap (Active & _ & Apart) High.
exists world,item;refine(conj Low(conj Cache(conj Placed(conj Gap(conj Active _))))).
pose proof(cache_regions_fit s tx world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
split.
- intros h H b len Region;destruct(Fit _ _ Region)as(L & Size & End).
destruct Active as(top & _ & _ & Ptr & _ & _ & _ & Bound & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia.
- intros h old fresh H Bl Tx Group r I b len c k Region Sg.
destruct(Fit _ _ Region)as(L & _).
assert(Below:w2n b+len<=w2n bs \/regions b len).
{ destruct Region as[(-> & ->)|Seg].
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->;left;lia.
- destruct(proj1(Gap _ _ Seg))as[Early|Late];[now left|right;exact(High _ _ Seg Late)]. }
destruct Below as[Early|Late];[|exact(Apart h old fresh H Bl Tx Group r I b len c k Late Sg)].
destruct(proj1 Group r I)as(_ & Away).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)c k).
{ apply Away;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
Qed.
End Qz321b.

Module Qz321c.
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
Import HostMemory.
Import SourceSemantics.
Import Qz1c09 Qz1f38 Qzd4 Qz44f Qzd52 Qz15c7 Qzd5d Qz321a Qz670 Qzc08 Qz8f2 Qz159 Qzc0d.
Import Qz321b Qz20d6 Qz1390.
Open Scope N_scope.

(* One compact interval covers the immutable witness forest. The arrays
   of a grown cache can be later than bs and need individual protection. *)
Definition admission_regions (bs world:word 64) item (base:word 64->N->Prop) b len:=
base b len \/ (b=world /\len=w2n bs-w2n world) \/
(instance_segments item b len /\w2n(block_key_address bs)+64<=w2n b).

Lemma admission_region_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item base:
witness_storage_cache s tx world item ->cache_placed s world bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(admission_regions bs world item base)s.
Proof.
intros (_ & (_ & Slot) & _ & Room & _) (_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _)
(_ & Ext & Apart) (Active & Size & Sep).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split;[exact Active|split].
- intros h H b len [B|[(-> & ->)|(Seg & _)]];[exact(Size h H b len B)| |exact(Ext h H b len(or_intror Seg))].
destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min & _).
destruct Active as(top & _ & _ & Ptr & _ & _ & Start & End & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia.
- intros h old fresh H Bl Tx Group r I b len c k [B|[(-> & ->)|(Seg & _)]] Sg.
+ exact(Sep h old fresh H Bl Tx Group r I b len c k B Sg).
+ destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min & _).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)c k).
{ apply(proj2(proj1 Group r I));[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
+ exact(Apart h old fresh H Bl Tx Group r I b len c k(or_intror Seg)Sg).
Qed.

Lemma admission_region_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf world item base:
w2n sponge_frontier<=w2n world ->w2n bs<=w2n log ->
witness_storage_cache s tx world item ->cache_placed s world bs ->
(forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\segment_apart log journal_bytes c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(admission_regions bs world item base)t ->
(forall b len a,admission_regions bs world item base b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a) ->
admission_cache t bs pl rows n bo arr tx log buf.
Proof.
intros Low Log Cache Placed Gap Name Dom Byte Layout Keep.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a L U;apply(Keep world (w2n bs-w2n world)a);[right;left;auto|unfold contained_word;lia|lia]. }
refine(reserve_high_cache t bs pl rows n bo arr tx log buf world item _ Low _ _ Gap Layout _).
- refine(cache_regions_frame s t tx tx world item Cache (N.le_refl _) Name Dom Byte _).
intros b len a [(-> & ->)|Seg] Cell.
+ apply Older;unfold contained_word in Cell;lia.
+ destruct(Gap b len Seg)as([Early|Late] & Sep & _).
* pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
apply Older;unfold contained_word in Cell;lia.
* apply(Keep b len a);[right;right;auto|exact Cell|unfold segment_apart in Sep;unfold contained_word in Cell;lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L U;apply Older;lia.
- intros;right;right;auto.
Qed.
End Qz321c.

Module Qz321d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Qz1c09 Qz26d6 Qz1c3 Qz118b Qz3 Qz17c Qz1 Qz19cc Qz44f Qz927 Qz18 Qz8e9 Qze78 Qz15c7 Qz1ddd Qz1ddc Qz17ec Qz13a0 Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz55 Qz321a Qz321c Qze3 Qz5 Qz1e Qz8f2.
Open Scope N_scope.
Definition located_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf:=
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->witness_cache_after_workspaces start world) /\
admission_cache s bs pl rows n bo arr tx log buf.

Lemma located_cache_data {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf c dir floor:
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros M Data Dom Byte Scan (Work & world & item & Low & Cache & Place & Gap & Lc).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
split;[now rewrite Gl|].
exists world,item;refine(conj Low(conj _(conj _(conj Gap _)))).
- refine(cache_regions_frame s t tx tx world item Cache (N.le_refl _) _ Dom Byte _).
+ now rewrite Gl.
+ intros;now rewrite Mem.
- apply(placed_cache_frame s t tx world bs item Cache Place);intros;now rewrite Mem.
- exact(proj1(ordinary_lookup_data s t bs pl rows n bo arr tx log buf _ c dir floor M Data Dom Byte Lc Scan)).
Qed.

Local Definition read_cut:=function_body guestFn_get_account.
Local Definition read_calls:=Eval vm_compute in fwd_iter 22(Qze78.callees read_cut).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Lemma read_world_check:
List.forallb(Qz17c.entry_ok (strlit "ws") read_member)(functions guestAst)=true /\
keeps_key (strlit "ws") read_member read_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Theorem account_located_cache input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key nib value (base:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out read_cut s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n log ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
(forall b len,base b len ->w2n bs<=w2n b) ->
query_owned base key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
evaluate(read_cut,s)=(Some(panSem.Return value),t) ->lower<=clock t ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Out Here Nib NB SB Floor Log Cell Buf Code High Q Name Layout Scan Run Time
(Work & world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & _ & w & K & Bound).
pose proof Nib as AtNib.
rewrite(output_descendant_nibble_origin input ctxt s0 k out s _ D Out Here)in Nib.
change(FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as <-.
set(regions:=admission_regions bs world item base).
assert(Cover:forall b len,regions b len ->w2n w+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ pose proof Cache as(_ & _ & _ & Room & Ready).
intros b len [B|[(-> & _)|(Seg & _)]];[specialize(High b len B);lia|lia|].
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
pose proof(reached_trans _ _ _ _ _ _ Out Here)as At.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ At)as Cs.
pose proof(run_keeps_key _ _ (proj1 read_world_check)(read_cut,s) Cs (proj2 read_world_check) _ t Run)as Gl.
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor regions w key value
D At AtNib NB SB ltac:(lia) ltac:(lia) Cover Cell Buf Code U P
(admission_region_layout s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
Scan Query Name Run Time)as(Lt & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[rewrite Gl;exact Work|].
exact(admission_region_cache s t bs pl rows n bo arr tx log buf world item base Low Log Cache Place Gap Gl Dom Byte Lt
(fun b len a R W _=>Keep b len a R W)).
Qed.
End Qz321d.

Module Qz321e.
Import Qz1f38 Qz44f Qzd2a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qz31fb Qz31fa Qz1623 Qzb04 Qz450 Qz784 Qz19d2 Qz2d9a Qz23 Qz31b Qze0 Qz18 Qz1de5 Qz2d9b Qz1de3 Qz2ac Qz5d5 Qz13a3 Qz8c7 Qz81 Qze3 Qz5 Qz1e Qz161d Qz600 Qz159 Qz173 Qz1c7 Qz1014 Qz22e7.
Import Qz3210 Qz321d Qz321a Qz1c09 Qz20d6 Qzc0d Qz1390 Qz11c8 Qzd52 Qz55 Qzd64 Qz8b7 Qz8f2 Qzd4 Qz15e6 Qz15c7 Qz670 Qzc08 Qze50.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,witness_cache_after_workspaces start world /\
witness_storage_cache m tx world item /\cache_placed m world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)m) ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->
lower<=clock p ->caller_table_links p ->
forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Index Source Head Tail Time Live tx' log' buf' J' B' Group'.
destruct(Source tx' log' buf' J' B' Group')
as(world & item & Work & Cache & Place & GapC & Layout).
destruct Index as(Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap).
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.

rewrite J' in Journal;injection Journal as <-;rewrite B' in Name;injection Name as <-.
pose proof Group' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T' & _).
pose proof Group as(h & _ & _ & H & _ & _ & _ & TxFit & _ & T & _).
rewrite T' in T;injection T as <-.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & hcat & tabcat & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).

destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At ltac:(lia) Head)as(alloc & key & ToAlloc & Hp & Sender & Transfer).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx' log' buf' c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G & C & Words & Move).

pose proof Work as(Sponge & _ & (digits & HpD & Dig) & _).
assert(Digits:digit_workspace_before start world).
{ intros w Hw;unfold heap_ptr_at in HpD,Hw;rewrite HpD in Hw;injection Hw as <-;exact Dig. }
destruct(recovery_cache_words input ctxt s0 k pre m p lower world D U P Root Fresh Time Head Sponge Digits)
as(Gl & Keep).
specialize(Keep alloc key ToAlloc Hp).
pose proof G as(h0 & _ & _ & H0 & _ & _ & _ & TxKey & _).
unfold heap_ptr_at in H0;rewrite Hp in H0;injection H0 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_domain _ _ _ _ A)as Dom.
pose proof(reached_byte_order _ _ _ _ A)as Byte.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx' ->
(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory p a=memory m a).
{ intros a L U0 Away;rewrite Keep by lia;exact(Words h a H Away ltac:(lia)). }
pose proof Cache as(Bind & (_ & Slot) & _ & Room & Ready).
pose proof Place as(loCache & hiCache & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- intros w W;rewrite Gl,Bind in W;injection W as <-;exact Work.
- exists world,item;split;[exact Sponge|split;[|split;[|split]]].
+ refine(cache_regions_frame m p tx' tx' world item Cache (N.le_refl _) Gl Dom Byte _).
pose proof(cache_regions_fit m tx' world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Sponge) Cache)as Fit.
intros b len x S W;pose proof(Fit b len S)as(_ & _ & Top).
destruct S as[(-> & ->)|Seg];unfold contained_word in W.
* apply Older;lia.
* pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
pose proof(proj1(proj2(proj2(GapC b len Seg))));apply Older;lia.
+ exists loCache,hiCache;split;[exact Min|].
apply(cache_bounded_frame m p world bs loCache hiCache (table_address item) Forest Eq Room).
intros x L U0;apply Older;lia.
+ intros b len Seg;destruct(GapC b len Seg)as(L & J & _ & Sides);exact(conj L(conj J Sides)).
+ destruct(Transfer bs pl rows n bo arr tx' log' buf' c dir floor _ ltac:(lia) ltac:(lia)
(Move _ Layout) C)as(_ & _ & (Active & Size & Apart) & _).
split;[exact Active|split].
* intros top Ptr0 b len R;exact(Size top Ptr0 b len(or_introl R)).
* intros top old fresh Htop Bl Tr Gr q I b len x k0 R;exact(Apart top old fresh Htop Bl Tr Gr q I b len x k0(or_introl R)).
Qed.
End Qz321e.

Module Qz321f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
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
Import Qz31fa Qz1c09 Qz1f38 Qz26d6 Qz6aa Qz1623 Qz17c Qz450 Qz19cc Qz44f Qzd63 Qzd5e Qz23 Qz31b Qzd52 Qz18 Qze78 Qzc0c Qz5d5 Qze1 Qz8c7 Qz81 Qz11c8 Qz321e Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz8cb Qzce0 Qz159 Qz8c5 Qz10e4 Qz4f Qzc0d.
Open Scope N_scope.

Local Definition fresh_calls:=Eval vm_compute in fwd_iter 12(Qze78.callees Qz8c7.fresh_tx_call).
Local Definition fresh_member f:=List.existsb(fun g=>bool_decide(f=g))fresh_calls.
Lemma fresh_world_check:
List.forallb(Qz17c.entry_ok (strlit "ws") fresh_member)(functions guestAst)=true /\
keeps_key (strlit "ws") fresh_member Qz8c7.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Definition prior_cache (start pre:state 64 HostMemory.HostMemory) (bs bo arr log:word 64) :=
exists hp world item old,heap_ptr_at pre hp /\witness_cache_after_workspaces start world /\
witness_storage_cache pre hp world item /\cache_placed pre world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
List.Forall2(represents_block_row pre bs)(block_rows++[account_index_table])old /\
instance_group pre hp(cache_regions world item)old.




Import Qz15c7 Qz8b7 Qzd64.
Lemma prior_cache_allocate (start pre m:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call pre ->
lower<=clock pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,m) ->
prior_cache start pre bs bo arr log ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,witness_cache_after_workspaces start world /\
witness_storage_cache m tx world item /\cache_placed m world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)m.

Proof.
intros M Base U P At Time Fresh Seed Active.
destruct Seed
as(hp & world & item & old & H & Work & Cache & Place & Gap & Bl & Group).
destruct(fresh_call_block_frame start pre m lower M Base At U P Time Fresh)as(tx0 & Ptr & T & (_ & Dom & Byte & Words)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Active as(_ & _ & _ & _ & _ & _ & Bt & _ & _ & T0 & _).
rewrite T in T0;injection T0 as <-.
destruct(fresh_record_geometry start pre m M Base At Fresh)as(addr & stop & Lo & Next & T1 & Q & Al & Span & Tables).
rewrite T in T1;injection T1 as <-.
pose proof Work as(Low & _).
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low).
pose proof(cache_regions_fit pre hp world item Min Cache)as Fit.
pose proof(run_keeps_key _ _ (proj1 fresh_world_check)(Qz8c7.fresh_tx_call,pre)
(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_world_check) _ m Fresh)as Gl.
exists world,item;split;[exact Work|split;[|split;[|split;[exact Gap|]]]].
- refine(cache_regions_frame pre m hp hp world item Cache (N.le_refl _) Gl Dom Byte _).
intros b len x S W;destruct(Fit _ _ S)as(L & _ & Top);unfold contained_word in W;apply Words;lia.
- apply(placed_cache_frame pre m hp world bs item Cache Place);intros;apply Words;unfold sourceBase in Min;lia.
- split;[exact Active|split].
+ intros h Hh b len R;destruct(Fit _ _ R)as(L & Size & Top).
unfold heap_ptr_at in Hh;rewrite Q in Hh;injection Hh as <-;lia.
+ intros h os fs Hh O F0 Gr.
assert(B0:88<=w2n bs).
{ destruct Active as(top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exact(proj1(Bounds bs 80 (or_introl(or_introl(conj eq_refl eq_refl))))). }
pose proof(block_bindings_older pre m bs hp old B0 Bt Dom Words Bl)as Bm.
pose proof(Fit world 40(or_introl(conj eq_refl eq_refl)))as(_ & _ & Wtop).
destruct(record_instances m hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
pose proof(extend_by_transaction pre m hp stop _ old fresh Group
(fun b len R=>proj2(proj2(Fit b len R)))ltac:(lia) ltac:(lia) Dom Byte Words Layout)as All.
assert(Eo:os=old).
{ refine(bound_instance_list_unique m h stop bs _ os old O Bm _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _ (or_introl I)))). }
assert(Ef:fs=fresh).
{ refine(bound_instance_list_unique m h stop hp _ fs fresh F0 Slots _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _ (or_intror I)))). }
subst os fs;intros r I b len x k0 R;exact(proj2(proj1 All r I)b len x k0(or_introl R)).
Qed.
End Qz321f.

Module Qz3220.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz31fa Qz1c09 Qz1f38 Qz6aa Qz1623 Qzd4 Qz10e0 Qz450 Qz44f Qz23 Qz31b Qz18 Qz1255 Qzc0c Qz10aa Qz5d5 Qzd5d Qz11c8 Qz321f Qz5 Qz670 Qzc08 Qz1e Qz159 Qz3202 Qzc0d.
Import Qz1767.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* Only relocated cache segments require an extra reservation. *)
Definition entry_cache (start pre:state 64 HostMemory.HostMemory) (bs arr:word 64):=
exists hp world item,heap_ptr_at pre hp /\witness_cache_after_workspaces start world /\
witness_storage_cache pre hp world item /\cache_placed pre world bs /\
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b /\
represented_rows pre bs (fun old=>forall r,List.In r old ->
forall c k,instance_segments r c k ->segment_apart b len c k)).

Definition admission_entry_cache (start e:state 64 HostMemory.HostMemory) lower:=
forall pre m first bs pl rows n bo arr ws cells,
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
entry_cache start pre bs arr.

Import Qz3 Qz1c3 Qz1393 Qz2a73 Qz81.

(* The same prior rows serve ordinary admission and the history system call.
   Only the origin of the block allocation depends on the caller. *)
Lemma catalog_entry_prior input ctxt s0 k init p pre bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init init ->reached output_init init p pre ->
prior_withdrawal_catalog pre bo arr pl rows n bs cell ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
entry_cache start pre bs arr ->prior_cache start pre bs bo arr log.
Proof.
intros D start Init To Cat J (hp & world & item & H & Work & Cache & Place & Gap).
destruct Cat as((B & _) & (idx & Journal) & Indexed & top & directory & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & Code & _).
destruct Journal as(_ & key & log0 & _ & _ & _ & K & J0 & _ & _ & Before & End & After & _).
rewrite J in J0;injection J0 as <-.
destruct Indexed as(hp0 & log0 & buf & old & r0 & H0 & J0 & _ & _ & _ & _ & Bl & Group & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
pose proof(initialized_output_storage_order input ctxt s0 k init _ pre bs key D Init To B K)as Order.
exists hp,world,item,old;refine(conj H(conj Work(conj Cache(conj Place(conj _(conj Bl _)))))).
- intros b len Seg;destruct(Gap b len Seg)as[Low|[High _]];unfold segment_apart;lia.
- split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Away);split;[exact Ready|].
intros b len c size Region Sg.
pose proof Work as(Low & _).
pose proof(cache_regions_fit pre hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache b len Region)as(L & _).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)c size).
{ apply Away;[unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in Prefix|-*;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Region as[(-> & ->)|Seg].
+ destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->;lia.
+ destruct(Gap b len Seg)as[Early|[_ Late]];[lia|exact(Late hp old Bl (fun q InQ=>proj1(proj1 Group q InQ)) r I c size Sg)].
Qed.

Theorem system_entry_prior input ctxt s0 k sys lower bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
lower<=clock sys ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
entry_cache start sys bs arr ->prior_cache start sys bs bo arr log.
Proof.
intros D start U P At Time Cat J Cache.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(observed_block_allocation _ _ start sys lower system_after_record M (declaration_base _ _ _ D) U P At Time)
as(other & init & Bo & Init & Ptr0 & To).
exact(catalog_entry_prior input ctxt s0 k init _ sys bs bo arr pl rows n cell log D Init To Cat J Cache).
Qed.
End Qz3220.

Module Qz3221.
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
Import extra.
Import HostMemory.
Import Qz1ef9 Qz1c09 Qz2698 Qz267a Qz17c Qz1b3 Qz1b4 Qz189a Qzf46 Qzf Qz18 Qz2ac Qz306c Qz5 Qz670 Qzc08 Qz159.
Import Qz31d4 Qz3220 Qz21ab Qzc0d Qzed2 Qze96.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


(* The history call can inherit arrays allocated by the beacon call.
   Such arrays lie above the block output and below this transaction.
   Growth in this call allocates above the output packet. *)
Definition history_bands (bs arr tx packet:word 64) item :=
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b /\w2n b+len<=w2n tx) \/ w2n packet+96<=w2n b.

Lemma same_history_item (s:S) h hp ws w item next:
witness_storage_cache s h ws item ->witness_storage_cache s hp w next ->next=item.
Proof.
intros (Key & (_ & At) & _ & _ & B' & W' & S' & T') (K & (_ & Slot) & _ & _ & B & W & St & T).
rewrite K in Key;injection Key as <-.
rewrite Slot in At;injection At as Same.
pose proof(read_reusable_instance s h item
(conj B'(conj W'(conj S'(fresh_contents_reusable _ _ _ _ _ _ T')))))as X.
pose proof(read_reusable_instance s hp next
(conj B(conj W(conj St(fresh_contents_reusable _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;rewrite X in Y;exact(eq_sym Y).
Qed.

Lemma history_bands_step (bs arr tx packet hp:word 64) item next:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
w2n packet+96<=w2n hp ->cache_separation_step hp item next ->
history_bands bs arr tx packet item ->history_bands bs arr tx packet next.
Proof.
intros L A B C D Step Old c k Seg.
assert(Block:segment_apart bs (w2n arr+128-w2n bs) c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold segment_apart;lia. }
assert(Tx:segment_apart tx (w2n packet+96-w2n tx) c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold segment_apart;lia. }
unfold segment_apart in *;lia.
Qed.

Theorem history_bands_prefix (start sys head:S) lower bs arr tx packet:
mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
entry_cache start sys bs arr ->
(exists w q,live_cache sys w q /\witness_storage_cache head tx w q) ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
exists ws item,live_cache x ws item) ->
packet_growth head lower packet ->
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->history_bands bs arr tx packet item.
Proof.
intros M L A B C (h & world & old & _ & _ & Witness & _ & Layout)
(w0 & q & (top & _ & _ & _ & Base & First) & Second) Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next (hp & _ & _ & _ & _ & New).
rewrite(same_history_item head tx hp w0 w q next Second New).
pose proof(same_history_item sys h top world w0 old q Witness First)as E;subst q.
intros c k Seg;destruct(Layout c k Seg)as[Low|[High _]];[now left|right;left].
exact(conj High (proj2(proj2(cache_regions_fit head tx w0 old Base Second c k(or_intror Seg))))).
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws & item & Cache).
intros w next New.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a P))as Ma.
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 Ma) eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct(classic(descriptor_change a b ws (table_address item)))as[Change|Same].
+ destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit & Carry).
exact(history_bands_step bs arr tx packet hp item next L A B C Fit Carry (IH ws item Cache)).
+ pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End Qz3221.

Module Qz3222.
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
Import extra.
Import HostMemory.
Import Qz1ef9 Qz1c09 Qz2698 Qz267a Qz17c Qz1b3 Qz1b4 Qz189a Qzf46 Qzf Qz18 Qz2ac Qz306c Qz5 Qz670 Qzc08 Qz159.
Import Qz31d4 Qz3220 Qz21ab Qzc0d Qzed2 Qze96.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3221.
(* Track every older segment in one statement. The active cache may
   move repeatedly before the exact finishing iteration. *)
Theorem history_cache_prefix (head:S) lower tx packet old:
mapped head ->w2n tx<=w2n packet ->
(exists ws,witness_storage_cache head tx ws old) ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
exists ws item,live_cache x ws item) ->
packet_growth head lower packet ->
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->cache_separation_step tx old item.
Proof.
intros M C (w0 & First) Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next (hp & _ & _ & _ & _ & New).
rewrite(same_history_item head tx hp w0 w old next First New).
intros p k _ _ _ Clear;exact Clear.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws & item & Cache).
intros w next New.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a P))as Ma.
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 Ma) eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct(classic(descriptor_change a b ws (table_address item)))as[Change|Same].
+ destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit & Carry).
intros p k L W Bound Clear.
exact(Carry p k L W ltac:(lia)(IH ws item Cache p k L W Bound Clear)).
+ pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End Qz3222.

Module Qz3223.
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
Import Qz111f Qz1c09 Qz107e Qz114a Qz118c Qzed2 Qz31db Qz2c04 Qz3076 Qz5 Qz670 Qzc08 Qz159 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz2c1c.

Definition selected_cache_reads (s:S) ceiling (owns:word 64->N->Prop) b len:=
owns b len /\w2n b+len<=ceiling /\
forall ws item,live_cache s ws item ->forall c k,instance_segments item c k ->segment_apart b len c k.

Lemma selected_cache_clear s ceiling owns:cache_clear_of (selected_cache_reads s ceiling owns) s.
Proof. intros ws item L b len (_ & _ & Clear);exact(Clear ws item L). Qed.

(* Directory witnesses may include additional records. Keep only the
   common records, so the separation witness need not know the owner. *)
Theorem select_cache_reads s dir lo ceiling owns:
covered_reads dir lo ceiling owns s ->cache_read_layout s dir ->
covered_reads dir lo ceiling (selected_cache_reads s ceiling owns) s.
Proof.
intros(h & ps & rs & zs & ix & Ptr & (m & Old & Limit & Id & Live) & Span)
(hp & parts & records & zones & index & Dir & Name & Ready & Clear).
pose proof(proj1 Dir)as H.
assert(U:forall u,heap_ptr_at s u ->u=hp)by(intros u Hu;unfold heap_ptr_at in Hu,H;rewrite H in Hu;now injection Hu).

pose proof(U h Ptr)as ->;pose proof(U m (proj1 Old))as ->;
assert(ix=index).
{ refine(reusable_address_unique s hp hp ix index (fresh_instance_is_reusable _ _ _ Live)
(fresh_instance_is_reusable _ _ _ Ready) _);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v /\records v).
pose proof(history_directory_meet s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,directory_read_piece s hp dir ps common zs b len ->
directory_read_piece s hp dir ps rs zs b len /\directory_read_piece s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] & N)|(v & k & [L _] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto.
- apply(directory_read_piece_origin s s hp hp dir parts ps records zones Dir (fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] & N)|(v & k & [_ L] & Slot & N)]].
+ now left.
+ right;left;auto.
+ right;right;exists v,k;auto. }
assert(Seen:history_frozen s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
exists hp,ps,common,zs,index;refine(conj H(conj Seen _)).
intros b len Q.
assert(Prev:directory_read_piece s hp dir ps rs zs b len \/instance_segments index b len).
{ destruct Q as[D|D];[left;exact(proj1(Back b len D))|now right]. }
destruct(Span b len Prev)as(Own & Lo & End).
split;[|auto];split;[exact Own|split;[exact End|]].
intros ws item L;apply(Clear ws item L b len).
destruct Q as[D|D];[left;exact(proj2(Back b len D))|now right].
Qed.
End Qz3223.

Module Qz3224.
Import Qz2c1c.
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
Import Qz111f Qz1c09 Qz107e Qz114a Qz118c Qzed2 Qz31db Qz2c04 Qz3076 Qz5 Qz670 Qzc08 Qz159 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3223 Qz21ab Qz118d Qz18 Qzc09 Qzc0d.

(* Transfer the spatial fact independently of the catalog's choice of
   unused records. The new state need only retain the common reads. *)
Lemma cache_read_layout_step (s t:S) dir hp top parts records zones index ws item:
cache_read_layout s dir ->live_cache s ws item ->live_cache t ws item ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
cache_read_layout t dir.
Proof.
intros Seed Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep.
pose proof(proj1 Dir)as H.
pose proof(catalog_reads_before_frontier _ _ _ _ _ _ _ Dir (N.le_refl _))as Limit.
assert(Fz:history_frozen s dir (w2n hp) parts records zones index).
{ exists hp;auto. }
assert(Any:covered_reads dir 0 (w2n hp) (fun _ _=>True) s).
{ exists hp,parts,records,zones,index;refine(conj H(conj Fz _)).
intros b len P;split;[exact Logic.I|split;[lia|]].
destruct P as[D|D];[exact(proj1 Limit b len D)|exact(proj2 Limit index Name Ready b len D)]. }
pose proof(select_cache_reads s dir _ _ _ Any Seed)as Sel.
destruct(covered_step dir _ _ _ s t hp top parts records zones index Sel Fz M H Ptr Grow Dom Byte A I Keep)
as(h & ps & rs & zs & ix & P & (m & D & L & N & R) & Span).
pose proof(proj1 D)as Q;unfold heap_ptr_at in P,Q;rewrite P in Q;injection Q as <-.
exists h,ps,rs,zs,ix;refine(conj D(conj N(conj R _))).
intros w q Live b len Piece.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(selected_cache_clear s (w2n hp) (fun _ _=>True) ws item Before b len (proj1(Span b len Piece))).
Qed.
End Qz3224.

Module Qz3225.
Import Qz2c29.
Import Qz54.
Import Qz2c1c.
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
Import Qz111f Qz1c09 Qz107e Qz114a Qz118c Qzed2 Qz31db Qz2c04 Qz3076 Qz5 Qz670 Qzc08 Qz159 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3223 Qz21ab Qz118d Qz18 Qzc09 Qzc0d.

Import Qz3224.
Import Qz2c28.

Lemma builder_cache_layout_step (s t:S) dir hp top parts records zones index ws item:
builder_cache_layout s dir ->live_cache s ws item ->live_cache t ws item ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
builder_cache_layout t dir.
Proof.
intros (Layout & Zones) Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep;split.
- exact(cache_read_layout_step s t dir hp top parts records zones index ws item Layout Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep).
- exact(zone_layout_step s t dir hp top parts records zones ws item Zones Before After Dir M Dom Byte Ptr Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End Qz3225.

Module Qz3226.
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

Import Qz1c09 Qz107e Qz1051 Qz1144 Qz17c Qz114a Qz1b3 Qz1b4 Qz189a Qzf Qz18 Qz2e5 Qz2ac Qz2c29 Qz3225 Qz2c04 Qz2c39 Qz2c05 Qz3076 Qz2c3a Qz31dc Qz2c27 Qz234d Qz670 Qzc08 Qz17b7 Qz159.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_zone_start (s:S) dir area tx:
history_reads_within s dir (bounded_reads area tx) ->
history_zone_gap s dir tx (dimword 64).
Proof.
intros(h & ps & rs & zs & D & _ & _ & Lists).
exists h,ps,rs,(common_list_zones zs (fun _ _=>bounded_reads area tx)).
split;[exact(resident_directory s h dir ps rs zs _ D Lists)|].
intros ad j b n Known [_ (p & len & (Bound & _) & Lo & Hi)].
left;lia.
Qed.

Theorem history_live_zone_limit (Live:S->Prop) head dir (tx:word 64) high lo owns:
mapped head ->covered_reads dir lo (w2n tx) owns head ->
history_zone_gap head dir tx (dimword 64) ->
history_read_writes Live head dir (w2n tx) high lo owns ->
forall x,live_history Live head x ->enters_loop frame_guard x=true ->high+1<clock x ->
history_zone_gap x dir tx (dimword 64).
Proof.
intros M Cover Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- destruct Seed as(h & ps & rs & zs & Dir & Gap).
exists h,ps,rs,zs;split;[exact(catalog_directory_same_frame head (initial_frames head) h dir ps rs zs eq_refl Dir)|exact Gap].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
pose proof(history_live_limit Live head dir (w2n tx) high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia) La (Lb Again) Reads)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _) & Keep).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached head a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(history_zone_step a b dir tx (dimword 64) hp top parts records zones (IH On ltac:(lia))
Dir Ma D B Pt Grow _ (fun p len J=>Keep p len(or_introl J))).
refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (frame_iteration,dec_clock a)(proj1 Ma) _ _ _ Run);
vm_compute;reflexivity.
Qed.

Definition history_scan_limits (s:S) dir (tx:word 64) :=
history_read_limit s dir (w2n tx) /\history_zone_gap s dir tx (dimword 64).

Lemma history_layout_limits_step (s t:S) dir hp top parts records zones index ws item (tx:word 64):
history_zone_gap s dir tx (dimword 64) ->
history_frozen s dir (w2n tx) parts records zones index ->
builder_cache_layout s dir ->live_cache s ws item ->live_cache t ws item ->
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len,directory_read_piece s hp dir parts records zones b len \/instance_segments index b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
builder_cache_layout t dir /\history_scan_limits t dir tx.
Proof.
intros Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep.
pose proof Frozen as(h & Dir & _ & Name & Ready).
pose proof(proj1 Dir)as Ph;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
split;[exact(builder_cache_layout_step s t dir hp top parts records zones index ws item Layout Old New Dir Name Ready M Pt Grow Dom Byte A I Keep)|].
split.
- exact(history_frozen_limit t dir (w2n tx) parts records zones index
(history_frozen_step s t dir (w2n tx) parts records zones index hp top Frozen M H Pt Grow Dom Byte A I Keep)).
- exact(history_zone_step s t dir tx (dimword 64) hp top parts records zones Gap Dir M Dom Byte Pt Grow A
(fun p len J=>Keep p len(or_introl J))).
Qed.
End Qz3226.

Module Qz3227.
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
Import Qz111f Qz116d Qz118d Qz114a Qz1105 Qz2c26 Qz3072 Qz2c27 Qz2bf8 Qz17fd Qz5 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Limit the catalog witness to the actual lists before the fence.
   Arbitrary extra records and unused vector capacity in a witness must
   not impose an empty-directory precondition on the second system call. *)
Lemma history_limited_lists (s:state 64 HostMemory.HostMemory) hp dir parts records zones (fence:word 64):
catalog_directory s hp dir parts records zones ->
catalog_reads_before s hp dir parts records zones (w2n fence) ->
history_zone_gap s dir fence (dimword 64) ->
let rs:=necessary_record s hp dir in
let zs:=history_zones zones fence (dimword 64) in
catalog_directory s hp dir parts rs zs /\
catalog_reads_before s hp dir parts rs zs (w2n fence) /\
(forall ad k p len,rs ad ->zs ad k p len ->w2n p+len<=w2n fence) /\
forall c k,catalog_protected_region parts records zones c k ->catalog_protected_region parts rs zs c k.
Proof.
intros D (Read & Ix) Gap rs zs.
pose proof(history_zone_buffers s dir fence (dimword 64) Gap hp (proj1 D))as Buff.
assert(Low:forall c k,directory_read_piece s hp dir parts rs zones c k ->w2n c+k<=w2n fence).
{ intros c k J;exact(Read c k (necessary_piece _ _ _ _ _ _ _ _ _ _ D J)). }
destruct(minimize_directory _ _ _ _ _ _ D)as(H & Name & Base & Bounds & Index & Lists).
split.
- refine(conj H(conj Name(conj Base(conj Bounds(conj Index _))))).
destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
* intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Hd & Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|left;apply Low;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*account_list_width k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
* intros ad A;destruct(Rc ad A)as(c & n & J & B);exists c,n;auto.
* intros ad k c n A ((b & m & J & L & U) & _).
destruct(Cov ad k b m A J)as(q & r & Old & Q & R);exists q,r;split;[exact Old|lia].
* intros ad peer k c n A B ((b & m & J & L & U) & _).
specialize(Sep ad peer k b m A B J);unfold segment_apart in *;lia.
* intros ad peer k j A B Diff c n q r ((b & m & J & L & U) & _) ((v & t & V & X & Y) & _).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold segment_apart in *;lia.
* intros ad k c n A ((b & m & J & L & U) & _);specialize(Fit ad k b m A J);lia.
- split;[exact(conj Low Ix)|split].
+ intros ad k p len A (_ & Clear);unfold segment_apart in Clear;pose proof(w2n_lt p);lia.
+ intros c n (Cover & Ad & Zone);split;[exact Cover|split].
* intros ad A;exact(Ad ad (A _ _ _ D)).
* intros ad k q r A ((v & t & V & X & Y) & _).
specialize(Zone ad k v t (A _ _ _ D) V);unfold segment_apart in *;lia.
Qed.

Theorem history_bounded_scan (s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor (fence:word 64) packet bytes:
history_bounded_catalog s bs pl rows n bo arr tx log buf cell dir floor packet bytes (w2n fence) ->
history_zone_gap s dir fence (dimword 64) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (_ & Reads) & IX) Gap.
destruct(history_limited_lists s hp dir parts records zones fence D Reads Gap)as(New & Limit & Small & Ret).
exists hp,parts,(necessary_record s hp dir),(history_zones zones fence (dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l (Sep r I c l S)).
- intros c l S;exact(Ret c l (Safe c l S)).
- destruct Floor as(L & A & Z);split;[exact L|split].
+ intros ad I;exact(A ad(I _ _ _ D)).
+ intros ad j c l I ((q & n0 & Q & Lo & Hi) & _).
exact(N.le_trans _ _ _ (Z ad j q n0 (I _ _ _ D) Q) Lo).
- destruct Regions as(C & A & E & F & I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.
End Qz3227.

Module Qz3228.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4a Qz2759 Qz139d Qz11bd Qz2766 Qz2763.
Import Qz3226 Qz2c27 Qz3227 Qz2c04 Qz15bc Qz17fd Qz2b29 Qz2753 Qz1765 Qz2756 Qz2b1b Qz1394 Qz2114 Qz54 Qzf0d Qz1783 Qz1144 Qz31dc Qz8b7 Qzd65 Qz670.
Import HostMemory.
Import Qzd62 Qz159.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma history_limits_frame (s t:S) dir tx:
state_frame t=state_frame s ->history_scan_limits s dir tx ->history_scan_limits t dir tx.
Proof.
intros E (L & h & ps & rs & zs & D & Gap).
split;[exact(history_limit_same s t dir _ E L)|].
exists h,ps,rs,zs;split;[exact(catalog_directory_same_frame s t h dir ps rs zs E D)|exact Gap].
Qed.

(* Bound the original lists by tx and the read pieces by the later fence.
   This permits records populated in the preceding system call. *)
Theorem history_scan_slab (s:S)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64)
msg fence first hp sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let bytes:=w2n stop-w2n packet in
runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
history_scan_limits s dir tx ->
runtime_tables_owning s bs tx msg fence first(fun b len=>owns b len \/storage_iterator_segments sources b len) ->
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p) ->
heap_ptr_at s hp ->w2n msg+176<=w2n packet ->message_warm_order s msg ->
source_carry s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp-w2n fence)
(storage_iterator_segments sources).
Proof.
intros owns bytes Packet (Reads & h & ps & rs & zs & D & End) Tables Above Ptr Room (A & K).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & _).
pose proof(history_catalog_meet s bs pl rows n bo arr tx log buf cell dir floor packet bytes (w2n tx) (w2n fence)
Packet Reads ltac:(lia))as Together.
assert(Gap:history_zone_gap s dir fence (dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(End ad j b len R Z);pose proof(w2n_lt b);unfold segment_apart in *;lia. }
split.
- exact(register_scan_from_warm_order_slab s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp
(runtime_base s bs tx msg fence first owns _ Tables) (or_intror(conj eq_refl eq_refl)) ltac:(lia) Ptr
(history_bounded_scan s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap) A K).
- split;[exact Tables|split;[intros b k a J C;reflexivity|]].
refine(kai_seed s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) sources _ Above).
destruct Together as(top & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (_ & Limit) & _).
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact Limit.
Qed.
End Qz3228.

Module Qz3229.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd65 Qz8b7 Qzd62 Qz1569 Qz15bc Qz1321 Qz1765 Qz2756 Qz275a Qz139d Qz54 Qz3226 Qz3228 Qzf0d Qzc08 Qz2114 Qz16da Qz159 Qz2b2c Qz170a.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Freeze the reservation and the write footprint together. The iterator
   can be selected later, after the account-scan witnesses are known. *)
Definition history_source_publication (t before:S)bs pl rows n bo arr tx log buf msg fence first packet stop :=
runtime_tables_owning t bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) /\
memaddrs before=memaddrs t /\be before=be t /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals t)k).

Theorem history_source_seed (tailfin before b:S)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
runtime_lookup_layout tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
storage_iterator_rows tailfin hp0 sources(storage_iterator_segments sources) ->
heap_ptr_at tailfin hp0 ->
(forall r,List.In r sources ->table_bytes r=32 ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))r) ->
(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
96<=bytes ->w2n msg+176<=w2n packet ->
runtime_registered_packet b bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
history_scan_limits before dir tx ->message_warm_order b msg ->
state_frame b=state_frame before ->
(forall p k,storage_iterator_segments sources p k ->w2n packet+96<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp0-w2n fence) (storage_iterator_segments sources).
Proof.
intros owns bytes (Tables & Db & Bb & Keep & Keys) Layout Rows H0 Sep Floor Len Msg Packet Limits Warm Frame.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:heap_ptr_at before hp0)by(unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/ storage_iterator_segments sources p k).
pose proof(tailfin_ext_runtime tailfin tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm sources hp0 _ owns
Tables Layout eq_refl eq_refl eq_refl Sep Rows H0)as Et.
pose proof(publish_runtime_tables tailfin before bs tx msg fence first ext packet bytes Et (or_introl Own) Len ltac:(lia) ltac:(lia) Msg Fit
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Db Bb Keep)as Eb.

assert(Above:forall p k,storage_iterator_segments sources p k ->w2n packet+96<=w2n p).
{ intros p k (r & I & W & J);pose proof(reusable_table_start tailfin hp0 r p k (proj1(Rows r I W)) J);pose proof(Floor r I W);lia. }
split.
- intros p k J;split;[exact(Above p k J)|].
pose proof(proj2(proj2(storage_segments_in_heap tailfin hp0 sources _ Rows H0 p k J))hp0 H0);lia.
- assert(Ptr:heap_ptr_at b hp0).
{ change(heap_ptr_at(state_frame b)hp0);rewrite Frame;exact Hb. }
refine(history_scan_slab b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources
Packet (history_limits_frame before b dir tx Frame Limits)
(runtime_tables_frame before b bs tx msg fence first ext Frame Eb) _ Ptr Msg Warm).
intros p k J;pose proof(Above p k J);lia.
Qed.
End Qz3229.

Module Qz322a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4a Qz2759 Qz139d Qz54 Qzf0d Qz670 Qz11bd Qz2766 Qz2114 Qz2763.
Open Scope N_scope.

(* The output stores preserve the outer directory unconditionally.
   Only the inner rows need an additional packet separation proof. *)
Definition iterator_publication {F}(t before:state 64 F) tx packet :=
storage_outer_snapshot t before tx /\
FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx) /\
forall p len a,segment_apart p len packet 96 ->contained_word p len a ->
memory before a=memory t a.

Lemma publish_history_iterator {F}(t before:state 64 F)bs tx msg fence first owns packet bytes:
runtime_tables_owning t bs tx msg fence first owns ->owns packet bytes ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
memaddrs before=memaddrs t ->be before=be t ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals t)k) ->
iterator_publication t before tx packet.
Proof.
intros Tables Own Len Room Fit Dom Byte Keep Keys.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
split.
- exact(conj Dom(conj Byte(publish_outer_words t before bs tx msg fence first owns packet bytes
Tables Own Len ltac:(lia) ltac:(lia) Room Fit Keep))).
- split;[rewrite Keys by(cbn;tauto);exact Ts|].
intros p len a Gap (Lo & Hi);apply Keep;intros i I E;subst a.
rewrite frame_slot_offset in Lo,Hi by lia;unfold segment_apart in Gap;lia.
Qed.

Theorem history_iterator_at_builder {F}(t before b:state 64 F)tx packet hp outer sources:
iterator_publication t before tx packet ->state_frame b=state_frame before ->
storage_iterator_directory t tx hp outer sources ->
storage_iterator_rows t hp sources(storage_iterator_segments sources) ->
storage_iterator_directory b tx hp outer sources /\
((forall p len,storage_iterator_segments sources p len ->segment_apart p len packet 96) ->
storage_iterator_rows b hp sources(storage_iterator_segments sources)).
Proof.
intros (Snap & Ts & Keep) Frame Directory Rows.
pose proof(storage_iterator_directory_snapshot t before tx hp outer sources Directory Snap Ts)as AtBefore.
split.
- refine(storage_iterator_directory_snapshot before b tx hp outer sources AtBefore
(storage_outer_snapshot_frame before before b tx Frame (storage_outer_snapshot_start before tx)) _).
change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));now rewrite Frame.
- intro Clear;refine(storage_iterator_rows_frame before b hp sources _ Frame _).
refine(storage_iterator_rows_kept t before hp sources _ Rows (proj1 Snap)(proj1(proj2 Snap)) _).
intros p len a J;exact(Keep p len a (Clear p len J)).
Qed.

Lemma history_iterator_after_accounts {F}(b mid:state 64 F)tx hp outer sources (Y:word 64->N->Prop):
storage_iterator_directory b tx hp outer sources ->
storage_iterator_rows b hp sources(storage_iterator_segments sources) ->
storage_outer_snapshot b mid tx ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) ->
(forall p len,storage_iterator_segments sources p len ->Y p len) ->
owns_kept(storage_iterator_segments sources)b mid ->
storage_iterator_directory mid tx hp outer sources /\storage_iterator_rows mid hp sources Y.
Proof.
intros Directory Rows Snap Ts Incl Keep.
exact(conj(storage_iterator_directory_snapshot b mid tx hp outer sources Directory Snap Ts)
(storage_iterator_rows_extend b mid hp sources _ Y Rows (proj1 Snap)(proj1(proj2 Snap)) Incl Keep)).
Qed.
End Qz322a.

Module Qz322b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qz1f41 Qz8b7 Qz1684 Qz3068 Qz3067 Qz1683 Qz1466 Qzc08.
Open Scope N_scope.

(* The directory can admit extra registered tables. Intersect the two
   registries at the actual transaction slot, so the floor proof can use
   its own witnesses without losing the cache and suspended-frame gaps. *)
Theorem history_floor_meet {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames low:
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
(exists addr,floored_live x bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first low) ->
exists address lo prior,w2n tx<=lo /\low<=lo /\
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
pointer_floor lo prior /\
registered_gap x prior (packet_observed bs tx msg fence first x frames lo).
Proof.
intros(_ & _ & _ & address & old & prior & Lower & Live & Floor & Gap)
(addr & other & Second & High).
assert(addr=address).
{ pose proof Live as(_ & _ & _ & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & _).
pose proof Second as(_ & _ & _ & _ & (_ & row & _ & _ & _ & Eq & (_ & (_ & Cell) & _) & _) & _).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(intersect_storage x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior other Live Second)
as(small & Meet & Spec).
exists address,(N.max old low),small;split;[lia|split;[lia|split;[exact Meet|split]]].
- intros p J;destruct(proj1(Spec p)J)as(A & B);exact(N.max_lub _ _ _ (Floor p A)(High p B)).
- intros hp q H R J b len c k Ob S.
refine(Gap hp q H R (proj1(proj1(Spec _)J)) b len c k _ S).
destruct Ob as[A|(Above & Tail)];[now left|right;split;[lia|exact Tail]].
Qed.
End Qz322b.

Module Qz322c.
Import Qz322b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qzd65 Qz1f0a Qz1c09 Qz20d6 Qz1833 Qz182f Qz184b Qz21ea Qz8b7 Qzd4 Qz46d Qz17c Qz18 Qz22f1 Qz306c Qz3068 Qz5 Qz670 Qzc08 Qz889 Qz159.
Import Qz22e9 Qz1e6f Qz6a5 Qz1684 Qz2769 Qzd52 Qz21ab Qz3067 Qz1683 Qz184e.
Import Qz22e7 Qz1466 Qze97.
Import list.
Import extra.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Use the same registered addresses for the journal replay and for
   choosing the rows that the storage iterator can visit. *)
Theorem history_replay_rows {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,y) ->group_pass x y log ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
forall low,(exists addr,floored_live x bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first low) ->
exists address lo,low<=lo /\

selected_live bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first
(fun r=>forall ws item,live_cache x ws item ->apart_from(instance_segments r)item) y lo.
Proof.
intros M Links (Before & After & Bo & Arr & _) Run Pass
Store low Extra.
pose proof Store as((ws & item & Gaps & Placed & Live & Rt) & _).
destruct(history_floor_meet x bs pl rows n bo arr tx log buf msg fence first frames low Store Extra)
as(address & lo & prior & Lower & High & Rx & Floor & Gap).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn & inner & _ & _ & Dir & _ & Tables & _).
pose proof Tables as(h & os & fs & wm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
pose proof(registered_replay x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia) Ord Low Regs Before ltac:(lia) Run Rx)as Ry.
destruct(registered_replay_rows y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L & Rows & Only).
exists address,lo;split;[exact High|exists L;split;[exact Rows|]].
intros r I w q Fresh c k b len S Seg.
destruct(live_cache_unique x ws item w q Live Fresh)as(-> & ->).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top old fresh warm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
assert(Prev:forall hp row,heap_ptr_at x hp ->reusable_instance_ready x hp row ->
registered_storage_table prior(table_address row) ->forall u j,instance_segments row u j ->segment_apart b len u j).
{ intros hp row P R Reg u j Part.
destruct(N.le_gt_cases (w2n b+len) lo)as[Small|Large].
- pose proof(proj1(inner_segment_span x hp row u j R Part)).
pose proof(Floor _ Reg);left;lia.
- apply(Gap hp row P R Reg b len u j);[|exact Part].
right;split;[lia|exists ws,item;auto]. }
pose proof(proj2(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len
Rx Rt (or_intror(or_intror Seg)) Pass Prev)top r(proj1 Layout)Ready(Only r I)c k S)as Clear.
unfold segment_apart in Clear|-*;tauto.
Qed.
End Qz322c.

Module Qz322d.
Import Qz1684.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qzd65 Qz1f0a Qz1c09 Qz20d6 Qz1833 Qz182f Qz184b Qz21ea Qz8b7 Qzd4 Qz46d Qz17c Qz18 Qz22f1 Qz306c Qz3068 Qz5 Qz670 Qzc08 Qz889 Qz159.
Import Qz322c Qz2769 Qz2766 Qz2114 Qz1321 Qz1569 Qz1bc Qz81 Qz54 Qz22e7 Qz1e6f Qz21ab Qze97.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition history_iterator_at {F}(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
exists hp0 outer sources hp old fresh warm,
heap_ptr_at t hp0 /\storage_iterator_directory t tx hp0 outer sources /\
storage_iterator_rows t hp0 sources(storage_iterator_segments sources) /\
(forall w q,live_cache before w q ->apart_from(storage_iterator_segments sources)q) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
runtime_lookup_layout t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm /\
forall row,List.In row sources ->table_bytes row=32 ->
low<=w2n(table_address row) /\
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))row.

Definition history_iterator {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first :=
forall low,(exists addr,floored_live x bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first low) ->
history_iterator_at low t before bs pl rows n bo arr tx log buf msg fence first.

Lemma history_iterator_back {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:
history_iterator x t t bs pl rows n bo arr tx log buf msg fence first ->
(forall w q,live_cache before w q ->live_cache t w q) ->
history_iterator x t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Initial Back low Extra;destruct(Initial low Extra)as(h & outer & src & hp & o & f & a & Ptr & Dir & Ready & Clear & Other).
exists h,outer,src,hp,o,f,a.
exact(conj Ptr(conj Dir(conj Ready(conj (fun w q Q=>Clear w q(Back w q Q)) Other)))).
Qed.

(* Return a single iterator directory. Its inner rows are simultaneously
   separate from one another, the runtime tables and the live cache. *)
Theorem history_return_rows {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor ws item:
mapped x ->caller_table_links x ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(epilogue_call,x)=(None,ep) ->group_pass x ep log ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(root_finish,ep)=(None,fin) ->state_frame t=state_frame fin ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
live_cache x ws item ->live_cache t ws item ->
history_iterator x t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Links Bounds Epi Pass Store Root End Bs Ts Old New low Extra.
destruct(history_replay_rows x ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Epi Pass Store low Extra)
as(address & lo & Low & Live).
pose (Good:=fun r=>forall w q,live_cache x w q ->apart_from(instance_segments r)q).
destruct(selected_live_heap bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first Good t lo
(or_intror(ex_intro _ ep(ex_intro _ fin(conj(mapped_preserved _ _ _ _ Epi M)(conj Live(conj Root End)))))))
as(s & Safe & Mem & Dom & Byte & Heap).
destruct(selected_return_extract bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first Good t s lo Safe Mem Dom Byte Ts)
as(hp0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peers & Floor & Pair & Layout & Sep).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(H:forall p,heap_ptr_at s p ->heap_ptr_at t p)by(unfold heap_ptr_at;now rewrite Heap).
refine(conj(H _ Ptr)(conj Dir(conj Rows(conj _(conj Floor(conj Pair(conj _ _))))))).
- intros w q Q b len c k (r & I & W & S) B.
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
exact(Peers r I W ws item Old b len c k S B).
- pose proof Layout as(P & Al & Lim & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(runtime_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout
(H _ P) Al (conj(N.le_refl _)Lim) _ _ Dom Byte _).
+ now rewrite Bs,Bs0.
+ now rewrite Ts,Ts0.
+ intros;now rewrite Mem.
- intros r I W;destruct(Sep r I W)as(High & Clear & _);split;[lia|exact Clear].
Qed.
End Qz322d.

Module Qz322e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import words.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qz8c3 Qzd64 Qzdef Qzddb Qzd71 Qzc09 Qz662 Qz8d7 Qz1c3 Qz6aa Qz107e Qz8b7 Qz118b Qz117f Qz1180 Qz114b Qz11e5 Qz1148 Qz115a Qz1158 Qz1182 Qz1150 Qz1136 Qz1147 Qz1156 Qz114e Qzd4 Qz3 Qz17c Qz1 Qz114a Qz44f Qzd5e Qz23 Qz1181 Qz18 Qz8e9 Qz9d Qzc0c Qz10aa Qz2ac Qz5d5 Qzd5d Qz8de Qze1 Qz81 Qz54 Qz2bf9 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz6a5 Qz159 Qzc06 Qzd60 Qz8c5 Qz10e4 Qzcee Qz4f Qzd14.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem active_catalog_older_frame_within {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder M Group (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,OldHp;rewrite OldHp in H;injection H as <-.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsEnd & TxEnd & _ & _ & _ & _ & _ & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite OldHp in Ptr;injection Ptr as <-.
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Part a (Lo & End).
destruct(directory_piece_bounds s hp directory parts records zones Dir b len Part)as(Begin & _ & Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;right;right;left;reflexivity).
split.
- exact(active_table_frame s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl) _ _).
* apply Names;right;right;left;reflexivity.
* exact DirectoryKeep.
+ split.
* refine(proj1(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg (Lo & End).
destruct(proj1(proj1 All r Mem))as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
* split.
-- exact(separated_index_older_frame s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
apply(catalog_reads_within_frame s t hp top directory parts parts records zones area index
Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
Qed.

Theorem withdrawal_catalog_owned_record_set_within {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop) area:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group (hp & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions & Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsFit & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
destruct Snap as(os & fs & B & Y & Gr & Sep).
destruct(catalog_owned_record_set_snapshot s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query (ExtBounds hp (proj1 Dir)) ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep) Run)
as(top & more & Grow & Progress & Final & Tables & Retains & Keep & DirKeep).
destruct(catalog_index_owned_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index (proj1 Progress) Run)
as(Index' & h & dest & index & OldHp & NewHp & Name & Same & Old & New).
unfold heap_ptr_at in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(catalog_address_floor_after_growth hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(withdrawal_scan_regions_grow hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia) TxFit ltac:(lia) ltac:(lia) ltac:(lia) Regions).
- apply(catalog_reads_within_frame s t hp top directory parts more records zones area index
Dir Reads (fun b len D a C=>DirKeep b len a D C) Name Same Old New).
Qed.

Theorem catalog_code_mark_within {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
let addr:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(withdrawal_catalog_within_same_frame s en bs pl rows n bo arr tx log buf cell directory floor area Entry Catalog)as Before.
pose proof(proj1(active_record_set en fin bs pl rows n bo arr tx log builder false row _ addr (n2w 1) rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(withdrawal_catalog_owned_record_set_within en fin bs pl rows n bo arr tx log buf cell directory floor
false row (table_address item) addr(n2w 1)rv (fun _ _=>False) area Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction) ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction) Body)as(Final & _).
split.
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(withdrawal_catalog_within_same_frame fin t bs pl rows n bo arr tx log buf cell directory floor area Exit Final).
Qed.

Lemma active_catalog_storage_key_within {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n key)52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder key M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h & old & fresh & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
pose proof Regions as(_ & _ & _ & _ & Covered & Disjoint).
assert(DirKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H).
pose proof(catalog_pieces_apart s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered (proj1 Disjoint) (proj2 Disjoint) b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(active_storage_key_frame s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(catalog_directory_storage_key_frame s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(catalog_snapshot_frame s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(separated_storage_key_index_frame s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Full & _).
destruct(Ix hp os fs (proj1 Dir) Bs Tx Full)as(item & Name & _ & Order & Ready & _).
refine(catalog_reads_within_frame s t hp hp directory parts parts records zones area item
Dir Reads DirKeep Name ltac:(now rewrite Globals) Ready _).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Content (N.le_refl _) Width eq_refl Domain Byte).
intros b len a Seg (Lo & Hi);pose proof(instance_span s hp item b len Ready Seg)as(L & H).
apply Around;right;lia.
Qed.

Theorem output_active_catalog_get_code_within input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor area:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_code)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t (block_key_address bs) rv Ms Sk Fit Run)
as[(Data & Domain & Byte)|(u & mid & At & Key & Globals & Domain & Byte & Around & Mark & Final & DomainFinal & ByteFinal)].
- exact(active_catalog_storage_key_within s t bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia) ltac:(lia) Early (f_equal snd Data) Domain Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(active_catalog_storage_key_within s u bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia) ltac:(lia) Early Globals Domain Byte Around)as(Gr & Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(catalog_code_mark_within u mid bs pl rows n bo arr tx log buf cell directory floor area
Mu Gr Before Cell Buf ltac:(lia) Key Mark)as(Marked & Done).
pose proof(mapped_preserved _ _ _ _ Mark Mu)as Mm.
exact(active_catalog_storage_key_within mid t bs pl rows n bo arr tx log buf cell directory floor area
Mm Marked Done ltac:(lia) ltac:(lia) Early (f_equal snd Final) DomainFinal ByteFinal (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.

Theorem returning_catalog_witness_within input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
withdrawal_catalog_within en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
withdrawal_catalog_within last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct C as(hp & parts & records & zones & Dir & Snap & Ix & Address & Bound & Regions & Reads).
pose proof G as(h & old & fresh & Ptr & _ & Hi & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Geo:forall b len,directory_read_piece en hp directory parts records zones b len ->
w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top & Span & Final & Snapshot & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,directory_read_piece en hp directory parts records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a (Lo & End).
destruct(Geo b len Piece)as(Nibble & Sponge).
pose proof(directory_piece_bounds en hp directory parts records zones Dir b len Piece)as(_ & _ & Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Group & _).
destruct(Ix hp os fs (proj1 Dir) Bs Tx Group)as(item & Name & _ & _ & Ready & Apart & _).
assert(SameName:FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false)).
{ exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) Code
(proj2 witness_preserves_index) _ _ Run). }
apply(catalog_reads_within_frame en last hp top directory parts parts records zones area item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last hp top _ _ _ (table_lanes item) _ Content Span Width eq_refl Domain Byte).
intros b len a Seg (Lo & End).
pose proof(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End Qz322e.

Module Qz322f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import panLang.
Import Qz8c3 Qzd64 Qz1194 Qzd65 Qz662 Qz1c6 Qz8d7 Qz1c3 Qz6aa Qz8b7 Qzd4 Qz3 Qz1 Qze0b Qze31 Qze41 Qz8d5 Qz450 Qz44f Qz4a Qzde Qzd5e Qz23 Qz18 Qze40 Qzdf7 Qzdf2 Qzddc Qze19 Qzc0c Qz1099 Qz13a0 Qz13b7 Qz2ac Qze1f Qz5d5 Qz621 Qzd5d Qz64 Qz81 Qz54 Qz2bf9 Qz322e Qzd66 Qzbfc Qz906 Qze3 Qz5 Qz670 Qzab5 Qzc08 Qz1e Qz8f2 Qz6a5 Qz159 Qzd5b Qzd60 Qz8c5 Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returning_delegation_fee_catalog_within {F}(s t:state 64 F) child fee bs pl rows n bo arr tx log buf cell directory floor area:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(fee_for fee,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & Globals & Words).
pose proof G as(hp & old & fresh & Ptr & A & Limit & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(active_catalog_older_frame_within s t hp hp bs pl rows n bo arr tx log buf cell directory floor area
M G C Ptr Top A (conj(N.le_refl _)Limit) Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem owned_catalog_message_record_set_within {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret area:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,heap_ptr_at s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Ready:instance_group s hp owns(old++fresh))
by(eapply same_table_members;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h regular(os++fs) ->
forall item,List.In item(os++fs) ->apart_from owns item).
{ intros h os fs P Bl Tr All item I.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ destruct block.
- exact(owned_message_record_set s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(owned_message_record_set s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(withdrawal_catalog_owned_record_set_within s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns area Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.

Definition catalog_message_within area(s:state 64 F):=
message_tables_owning s bs tx msg fence first owns /\
withdrawal_catalog_within s bs pl rows count bo arr tx log buf cell directory floor area.

Lemma catalog_message_within_at_frame area(s t:state 64 F):
state_frame t=state_frame s ->catalog_message_within area s ->catalog_message_within area t.
Proof.
intros Frame (Tables & C);split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(withdrawal_catalog_within_same_frame s t bs pl rows count bo arr tx log buf cell directory floor area Frame C).
Qed.

Theorem owned_catalog_mark_transaction_within area(s t:state 64 F) addr:
mapped s ->catalog_message_within area s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->catalog_message_within area t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_within_at_frame area s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_within ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_within_at_frame area fin t Exit(conj Warm Final)).
Qed.

Theorem owned_catalog_mark_block_within area(s t:state 64 F) addr ret:
mapped s ->catalog_message_within area s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->catalog_message_within area t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_within_at_frame area s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_within ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_within_at_frame area fin t Exit(conj Warm Final)).
Qed.

End CatalogMessageMarks.

Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Theorem owned_catalog_optional_account_within area(s t:state 64 F) addr rv:
mapped s ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
exact(owned_catalog_optional_observer owns (catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(catalog_message_within_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(owned_catalog_mark_transaction_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)
(owned_catalog_mark_block_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)
s t addr rv).
Qed.

End OwnedAccountLookup.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

Theorem system_owned_catalog_optional_within input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
reached Qz1e.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
refine(owned_catalog_optional_account_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area
s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_within input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
area nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.

Theorem system_owned_catalog_account_within input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in *.
pose proof(@catalog_message_within_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:Catalog z).
{ apply(system_owned_catalog_optional_within input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit KeyFit D Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(AtFrame mid t (eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_within b mid hp top bs pl rows count bo arr tx log buf cell directory floor area
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.

Theorem system_owned_catalog_ext_code_within input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in *.
pose proof(@catalog_message_within_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(system_owned_catalog_account_within input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(output_active_catalog_get_code_within input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_within_same_frame post t bs pl rows count bo arr tx log buf cell directory floor area
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qz322f.

Module Qz3230.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0c Qze21 Qz13c3 Qze40 Qzd66 Qzd65 Qzd64 Qz8b7 Qz118b Qz111f Qz114b Qz114a Qz1157 Qz118d Qz118e Qz114e Qz1180 Qz114d Qz114c Qz10e4 Qzc0c Qz6aa Qzd5d Qz8c5 Qzd5e Qzd60 Qzc08 Qzc06 Qz662 Qz670 Qz159 Qz4f Qz184 Qze0b Qz64c Qz5bc Qz334 Qz3ab Qz17c Qz107e Qz54 Qz1 Qzd4 Qz5 Qz81 Qze1 Qz18 Qz1e.
Import Qz2bf9 Qz2c39 Qz13c4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem warm_message_retains_regions {F}(s t:state 64 F) child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx) ->
w2n tx<=w2n tab ->
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx).
Proof.
intros Cover G (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in *.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(warm_message_table s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
split;[exact Updated|].
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(state_frame setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:allocated_through(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact Hp|lia]. }
destruct(setter_keeps_frontier (w2n hp) setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C & P).
exact(run_keeps_key _ _ C (delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,contained_word b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(warm_message_observes_segment s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(warm_message_retains_peers s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & os & fs & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Active:active_block_transaction_tables s bs pl rows n bo arr tx log builder)
by(exact(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:instance_group s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item (in_or_app _ _ _ (or_introl In)))as(R & A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q (in_or_app _ _ _ (or_introl R)) (in_or_app _ _ _ (or_introl Q)) Ne). }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->table_address r<>tab).
{ destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(gas_cell s msg 152=Word(table_address selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite (map_app table_address pre) in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2 (map table_address(old++fresh)++map table_address pre)
(map table_address post)(table_address selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h & oq & fq & H & _ & _ & BoundsBs & BoundsTx & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(table_groups_data_frame s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a (in_or_app _ _ _ (or_introl In)) (OldPeers r In) Seg C))
as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(directory_piece_bounds s hp directory segments records zones Dir b len D)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads b len D));lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:instance_ready t top item).
{ pose proof Ready as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item) _ Content (proj1 Span) W eq_refl Domain Byte).
intros b len a S C;destruct(table_contents_segments _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1(proj1(proj2 Reads) item Index Ready b len S));lia|exact C]. }
exists top,segments,records,zones;split.
- exact(catalog_directory_piece_frame s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _ (or_introl eq_refl)) DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ intros high post fresh' H' B' T' G';unfold heap_ptr_at in H';unfold heap_ptr_at in Top.
rewrite Top in H';injection H' as <-.
destruct(record_groups_agree t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+ split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(catalog_reads_within_frame s t hp top directory segments segments records zones (bounded_reads area tx) item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End Qz3230.

Module Qz3231.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import words alignment.
Import panSem panProps.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd64 Qz1194 Qzd65 Qz662 Qz1c3 Qzdfe Qz107e Qz8b7 Qz13c8 Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qze10 Qze0b Qze2a Qze27 Qz2780 Qz13c2 Qze31 Qzaa3 Qze09 Qze05 Qz870 Qz450 Qze06 Qz2781 Qz16aa Qzd62 Qze51 Qz3e4 Qze23 Qze18 Qze22 Qz44f Qz4a Qzde Qze77 Qz23 Qz1695 Qz16ab Qz1697 Qz7ca Qz184 Qz18 Qze40 Qzdf7 Qz1765 Qz13a0 Qz2789 Qz2ac Qze1f Qz5d5 Qz3d2 Qze01 Qz621 Qze25 Qze1e Qz81 Qz8b8 Qz54 Qzd66 Qzdc9 Qze3 Qz5 Qz670 Qzd0e Qzc08 Qz1e Qz9a6 Qz8f2 Qz6a5 Qz13be Qz13bd Qz159 Qzd60 Qz1c7 Qz8c5 Qz13c4 Qze0c Qz13c3 Qz277f.
Import Qz2c39 Qz118e.
Import Qz322f Qz322e Qz3230 Qz2bf9.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

(* History carries the ordinary catalog. Index-pair preservation is unnecessary
   when the only observation is the transaction and its journal headers. *)
Theorem finished_warming_catalog_headers_history {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_within copied bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_within warmed bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(active_catalog_older_frame_within copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(bounded_reads area tx) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before & Kept).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(returning_delegation_fee_catalog_within s t child fee bs pl rows n bo arr tx log buf cell directory floor
(bounded_reads area tx) Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_ & _ & Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(tx_below_child s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|
exact(tx_below_child s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before & Kept).
split;[exact(proj2(warm_message_retains_regions s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write))|].
destruct(warm_message_table s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_ & _ & Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j & tb & Ij & Gj & Ca).
destruct(warm_message_retains_peers s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)
as(hq & oq & fq & wq & Hq & Blq & Trq & Wmq & Grq & NDq & Peer).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fq r Trq Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(row_binding_member s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))
as(xs' & w0 & ys' & Eq' & ((_ & Gw) & _)).
change(gas_cell s msg 152=Word(table_address w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(table_address q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(nodup_app_disjoint _ _ (table_address q) NDq).
+ rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+ rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.

Definition dispatch_copy_headers_history {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\(forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\state_frame t=state_frame ended /\
has_word gate(strlit "msg")msg /\leaf_table_slot gate msg 152 first /\
message_tables_owning gate bs tx msg fence first owns /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\
((raised=false /\delegation_exit gate ended gate false rv /\
active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within gate bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx))
\/ exists end_arm key stop copied last,
reached delegation_guard_tail gate dispatch_copy_rest copied /\(forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) /\
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within copied bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
leaf_table_slot copied msg 152 first /\message_warm_handle copied child msg /\delegation_exit gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\
state_frame last=state_frame fin /\has_word warmed(strlit "daddr")key /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_within warmed bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).

Theorem dispatch_through_delegation_copy_headers_history {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->frame_record child ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->leaf_table_slot s msg 152 first ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome raised rv,t) ->
dispatch_copy_headers_history s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold dispatch_copy_headers_history.
change(evaluate(code_resume_tail,s)=(preparation_outcome raised rv,t))in Run.
assert(Guard:exists gate ended,reached code_resume_tail s delegation_guard_tail gate /\
has_word gate(strlit "msg")msg /\state_frame gate=state_frame s /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\state_frame t=state_frame ended).
{ destruct raised;[eapply exceptional_delegation_guard|eapply returning_delegation_guard];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(active_block_transaction_tables(state_frame gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(withdrawal_catalog_within_same_frame s gate bs pl rows n bo arr tx log buf cell directory floor
(bounded_reads area tx) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a)
by(intros a _;change(memory(state_frame gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(finished_delegated_buffer gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(Qz7ca.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_within gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TF0 & FM0 & MF0 & FH0 & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-;destruct In;lia.
- destruct(header_above_block gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1 & H1 & _ & Hi1).
unfold heap_ptr_at in H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:leaf_table_slot copied child 168 first).
{ split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact WarmCell]. }
refine(finished_warming_catalog_headers_history copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia) _ Tail).
exact(allocated_message_query hp stop owns Al Room).
Qed.

Theorem delegated_code_headers_history input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_within bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(bounded_reads area tx)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_within bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(bounded_reads area tx)post /\
(forall a,contained_word tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_within_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (bounded_reads area tx)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_within input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(bounded_reads area tx)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
assert(TxEf:forall a0,contained_word tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(system_owned_ext_code_headers input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time (conj(proj1 Before)(read_ceiling _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(catalog_message_within_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (bounded_reads area tx)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.

Theorem system_dispatch_recipient_owned_headers_history input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within post bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
leaf_table_slot post msg 152 first /\message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
(message_warm_order s msg ->message_warm_order post msg) /\
(forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:withdrawal_catalog_within ent bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx)).
{ exact(withdrawal_catalog_within_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx)
(eq_trans En Same) C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_within input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (bounded_reads area tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_within_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx) Frame Catalog)|].
assert(TxRecip:forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(system_owned_ext_code_headers input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand (read_ceiling _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)) Base Front (conj CopyFit Query) Addr U P Call Cut)as TxK.
intros a In;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':contained_word tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(state_frame ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:message_warm_order s msg ->message_warm_order post msg).
{ apply warm_frame_slots;intros i RangeI;unfold gas_cell;apply Observed;left.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem normal_dispatch_headers_history input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
dispatch_copy_headers_history post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_within ended bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
txh_keep post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & TxGate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_within ended bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
txh_keep s ended tx).
{ intros s At Tables Catalog Final.
destruct(history_final_dispatch area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(message_tables_owning(state_frame ended)bs tx msg fence first base);now rewrite Frame.
- exact(withdrawal_catalog_within_same_frame last ended bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx)Frame Before).
- intros a H0;change(memory(state_frame ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart /\a<>(msg+n2w 112)%w /\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(tx_below_msg s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low & N1).
destruct(tx_below_msg s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_ & N2);auto.
- destruct(header_msg_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc & Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low & N1 & N2).
exact(final_dispatch_heap_word start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & TxCopied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- destruct(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval)as(T1 & C1 & K1).
exact(conj T1(conj C1(txh_trans post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before & TxWarm).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(delegated_code_headers_history input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & TxDone).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(history_delegated_result area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:txh_keep done_ tail tx).
{ intros a H0.
pose proof(narrow_message_tables done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a (memory done_ a) Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(tx_below_msg done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(header_msg_layout done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(tx_below_child done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(header_child_apart done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm)) as(T1 & C1 & K1);[| |exact Eval|].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_within_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx)Frame AfterCatalog).
+ split;[exact T1|split;[exact C1|]].
exact(txh_trans post gate ended tx Fit TxGate(txh_trans gate copied ended tx Fit TxCopied(txh_trans copied warmed ended tx Fit TxWarm
(txh_trans warmed done_ ended tx Fit TxDone(txh_trans done_ tail ended tx Fit TxTail(txh_trans tail end_arm ended tx Fit(txh_frame tail end_arm tx Frame)K1)))))).
Qed.

Theorem history_dispatch_headers input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(dispatch_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
txh_keep s t tx /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(system_dispatch_recipient_owned_headers_history input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)
as(post & last & value & Post & Continue & Return & Message & _ & New & NewCatalog & FirstPost & HandlePost & WarmPost & _ & TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Post)))as Mp.
pose proof(dispatch_through_delegation_copy_headers_history post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(normal_dispatch_headers_history input ctxt s0 k out sys s t post last lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P
SystemTime Cut Fr Ev Link Run Return Cover Copy)as(_ & BoundEnd & TxEnded).
split;[|exact BoundEnd].
refine(txh_trans s post t tx _ TxRecip TxEnded).
destruct Warm as(h & _ & _ & _ & _ & _ & _ & _ & TF & _ & _ & _).
pose proof(w2n_lt fence);lia.
Qed.
End HistoryHeaderArea.
End Qz3231.

Module Qz3232.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qz8c3 Qzd64 Qz1194 Qzd71 Qz662 Qz1c6 Qz8d7 Qz1c3 Qz6aa Qz8b7 Qz11e5 Qz13bc Qz1190 Qz13b8 Qzd4 Qz3 Qz1 Qz450 Qz44f Qzd5e Qz23 Qz7 Qz184 Qz18 Qz1099 Qz2ac Qz5d5 Qzd5d Qz64 Qzcdb Qzdd9 Qz81 Qz8b8 Qz54 Qzbfc Qz906 Qze3 Qz5 Qz670 Qzab5 Qzc08 Qz1e Qz8f2 Qz6a5 Qzd60 Qz8c5 Qz8f Qz118e Qz118f Qzde2 Qzdd7.
Import Qz2bf9 Qz322e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_mark_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then account_index_table else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[account_index_table] else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,leaf_table_slot s base(record_offset row)(table_address r)).
{ destruct block;cbn[base specs]in *.
- destruct(row_binding_member s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(row_binding_member s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address r))).
{ destruct block;cbn[kind base row]in *.
- exact(withdrawal_field_value s "bs" bs 72 (table_address r) Bs Slot).
- exact(withdrawal_field_value s "ts" tx 8 (table_address r) Ts Slot). }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Same:state_frame en=state_frame s)by(reflexivity).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(withdrawal_catalog_within_same_frame s en bs pl rows n bo arr tx log buf cell directory floor area Same Catalog)as Ce.
assert(De:gas_cell en base(record_offset row)=Word(table_address r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a In;rewrite Width in In.
refine(preblock_query_covered bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia) a In). }
assert(Tab:has_word en(strlit "t")(table_address r))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(active_record_set en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|split].
- apply(withdrawal_catalog_within_same_frame last (set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor area eq_refl).
refine(proj1(withdrawal_catalog_owned_record_set_within en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v (fun _ _=>False) area
Ge Ce Cell Buf Key Member De M Tab K V Fit _ ltac:(intros;contradiction) ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction) Eval)).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.

Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N)(area:word64->N->Prop).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition history_active {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_catalog_within s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma history_active_at_frame {F}(s t:state 64 F):state_frame t=state_frame s ->history_active s ->history_active t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_catalog_within_same_frame s t bs pl rows count bo arr tx log buf cell directory floor area Frame Catalog).
Qed.
Local Abbreviation AtFrame := history_active_at_frame.

Theorem history_active_optional_account_observe {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->history_active s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->history_active en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->history_active last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->history_active t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->history_active x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->history_active y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(history_mark_before x y bs pl rows count bo arr tx log buf cell directory floor area block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
split;[exact(conj New Final)|apply(Preserve x y);[|exact SeenX]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (AtFrame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem output_history_active_optional_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
history_active s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->history_active en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->history_active t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(history_active_optional_account_observe s t addr rv observe Preserve
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Seen Lo Hi A);[|exact Run].
intros en last v Here (Group & Catalog) SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here (conj Group Catalog) Ct' End SeenEn)].
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- exact(returning_catalog_witness_within input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor area
nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem output_history_active_account_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
history_active s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->history_active en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->history_active t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(output_history_active_optional_observe
input ctxt s0 k out en z addr lower v observe D Out FullHere (AtFrame s en eq_refl W) CatalogFloor Front Lo Hi eq_refl U P
Preserve (Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At)) Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(declaration_base _ _ _ D)as Base.
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & Keys).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
split.
- apply(AtFrame mid t Result).
exact(active_catalog_older_frame_within b mid hp top bs pl rows count bo arr tx log buf cell directory floor area
(path_mapped _ _ _ _ M Root) (proj1 B)(proj2 B) Hp Stop Al Span Domain Byte (fun a _ H=>Keep a H) Keys).
- apply(Frames mid t Result).
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.

Local Abbreviation code_body := (function_body guestFn_get_code).
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Theorem output_history_active_ext_code_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
history_active s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->history_active en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->history_active t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(output_history_active_account_observe
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P Preserve (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as Before.
pose proof(reached_trans _ _ _ _ _ _ Site CodeSite)as Full.
pose proof(output_active_catalog_get_code_within input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out Full (proj1 Before)(proj2 Before) CodeRun)as Done.
pose proof(proj2(output_active_catalog_get_code_and_words bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out Full
(conj(proj1 Before)(withdrawal_catalog_within_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Before))) CodeRun))as Words.
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ActiveAccountLookup.
End Qz3232.

Module Qz3233.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a3 Qz1191 Qz13a9 Qzce6 Qz8c7 Qzde0 Qzbfc Qz13aa Qz13ab Qz7 Qz8d7.

Import Qz13ad Qz11e5 Qz1393 Qz118b Qz1194 Qzd64 Qz8b7 Qzd65 Qzd61 Qz107e Qzdf7 Qz10aa Qz1c3 Qz6ad Qzde8 Qzde9 Qzdeb Qzdec Qz4ff Qz8cc Qz3b7 Qz3b8 Qz1c7 Qz7ca Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz23 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz159 Qz450 Qz44f Qz118e Qz184 Qzd4 Qz13ae Qzcc1 Qz4f9 Qz13af.
Import Qz13ac.
Import Qz13b0 Qz2c05 Qz3232.
Import Qz2bf9 Qz322e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Theorem history_after_external_code input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:
history_read_seed sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock ready /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within ready bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_transaction_catalog_after_fresh_with_journal start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & JournalName & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(ext_site,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys ext_site mid)in Mid.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv (proj1 Mm) Rest)as(target & Target).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:has_word ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached Qz1e.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
pose proof(history_fresh_catalog start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea
M Base FreshSite U P ltac:(lia) Fresh S Group Catalog)as Before.
assert(FreshWord:memory mid target=memory sys target).
{ apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S))) Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(output_history_active_ext_code_observe bs pl rows n bo arr tx log buf cell directory floor (plan tx) CellFit BufFit ltac:(lia) KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(history_active_at_frame bs pl rows n bo arr tx log buf cell directory floor (plan tx) mid ent eq_refl (conj Group Before))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia)) Seen) FreshWord _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish hp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime) Seen). }
destruct Observed as(Done & SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n sponge_frontier<=w2n bs)by lia.
assert(Order:storage_key_order bs tx)by(unfold storage_key_order;lia).
destruct(history_active_at_frame bs pl rows n bo arr tx log buf cell directory floor (plan tx) post ready eq_refl Done)as(Tables & Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.

Theorem history_wrapper_limit input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:
history_read_seed sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_within wrapper bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(history_after_external_code input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & JournalName & Ready & Ext & Exit & Cl & _ &
Front & KeyOrder & Floor & ArrBuf & Align & BufFit & Group & Catalog & Builder & target & Origin & TargetLow & TargetNear & TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(reached_domain _ _ _ _ From).
pose proof(Qz7ca.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Reflected key In)Route). }
destruct(active_catalog_older_frame_within ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(plan tx) Mr Group Catalog Ptr Hn Aln ltac:(lia) Dom Byte (fun a _ H=>Keep a H) Keys)as(WGroup & WCatalog).
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg hp first ak next
Group Ptr LowMsg Dom Byte Keep (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(recover_relative_route _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M) At W)as(parent & Self & Path).
pose proof(system_body_same_entry sys parent (proj1 Ms) Self)as <-.
assert(Target:has_word wrapper(strlit "target")target).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Origin. }
pose proof(system_message_target_binding start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qz3233.

Module Qz3234.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Base Classical.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import words alignment.
Import panLang.
Import Qzd64 Qzd65 Qzdfe Qz107e Qz8b7 Qzd4 Qze11 Qz1 Qz4a Qz23 Qz7ca Qz184 Qz3b8 Qze0 Qz18 Qz4a2 Qz3ba Qz1da Qze40 Qz4a1 Qzddc Qz8af Qzdbd Qz382 Qzd77 Qzd76 Qz2ac Qz5d5 Qz13b3 Qze25 Qze1 Qz81 Qz54 Qz2bf9 Qz322e Qzd66 Qz3b4 Qze3 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz4f Qzdc3 Qz1003 Qz1397 Qzdfa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem owned_catalog_heap_frame_within {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cover M Tables Catalog [Old Top Align Span Bs Ts Dom Byte Keep] Accounts Index.
split.
- exact(owned_message_tables_frame s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(active_catalog_older_frame_within s t hp top bs pl rows n bo arr tx log buf cell directory floor
area M Group Catalog Old Top Align Span Dom Byte (fun a _=>Keep a) _)).
intros k [<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.

Theorem process_open_within_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_within after bs pl rows n bo arr tx log buf cell directory floor area /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(narrow_message_tables s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(active_process_open_read_frame_and_globals input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) D U P Site Name Empty Group Run Time)
as(after & last & At & Body & Exit & Cur & (Child & Message) & Layout & Packet & Field & Env & Active & hp & Frame & Keys & Handles).
pose proof(message_before_frame s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(system_recipient_inputs_frame s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Keys;cbn;tauto).
pose proof(owned_catalog_heap_frame_within s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns Cover Ms Tables Catalog Frame Account Index) as Owned.
destruct Frame as [Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first).
{ intros [MappedSlot W];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact W|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter & Final).
assert(MessageFields:forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i).
{ intros i Offset;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.

Theorem process_open_preserves_owned_within input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_within after bs pl rows n bo arr tx log buf cell directory floor area /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(process_open_within_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after & last & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);intros a Bound;apply Keep;lia.
Qed.

Theorem returning_wrapper_process_catalog_within {F}(en ret:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg ptr out area:
mapped en ->has_word en(strlit "msg")msg ->allocated_region en msg ->gas_cell en msg 24=Word ptr ->
sourceBase<=w2n ptr ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_within en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->
exists entry mid frame hp stop,
reached message_wrapper en process_body entry /\evaluate(process_body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word entry(strlit "msg")msg /\table_heap_frame en entry hp stop /\
active_block_transaction_tables entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within entry bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Msg Reg Cell Low G C Run;pose proof(proj1 M)as Code.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper en) Run)
as(route & last & Path & Visit & _ & RouteRun).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps.
change(follows_route out_path route_body en route_site route)in Steps.
destruct(output_prefix_target en route route_site msg ptr Code Msg Reg Cell Steps)as(_ & Arg & Read & _).
destruct(ProofBatch0054.Qzdfa.ordinary_route_frame route last _ msg Arg (path_code _ _ Code _ _ Visit)
(system_guard_on_return route last msg ptr _ Arg Read Low RouteRun) RouteRun)
as(entry & mid & packet & frame & _ & At & Body & Frame & Message).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Full.
destruct Reg as(hp & fp & sp & Arena & Ord & Fit).
destruct(output_prefix_heap en route route_site hp fp sp Code Arena Ord Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next hp(n2w 96))in *.
assert(Hp:heap_ptr_at en hp)by exact(proj1 Arena).
assert(Top:heap_ptr_at entry stop)
by(change(heap_ptr_at(state_frame entry)stop);rewrite Frame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n hp<=w2n stop<=w2n heap_limit)by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Dom:memaddrs entry=memaddrs en)by exact(reached_domain _ _ _ _ Full).
pose proof(Qz7ca.reached_byte_order _ _ _ _ Full)as Byte.
assert(Words:forall a,w2n a+8<=w2n hp ->memory entry a=memory en a).
{ intros a End;change(memory(state_frame entry)a=memory en a);rewrite Frame;exact(Keep a End). }
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals entry)key=FLOOKUP(globals en)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(state_frame entry))key=FLOOKUP(globals en)key);rewrite Frame.
exact(prefix_keeps_key key(Reflected key In) en route route_site hp fp sp Code Arena Ord Steps). }
pose proof(active_catalog_older_frame_within en entry hp stop bs pl rows n bo arr tx log buf cell directory floor area
M G C Hp Top Align Bound Dom Byte (fun a _ H=>Words a H) Keys)as Done.
assert(Fr:table_heap_frame en entry hp stop).
{ constructor;try assumption;[apply Keys;left;reflexivity|apply Keys;right;left;reflexivity]. }
exists entry,mid,frame,hp,stop;exact(conj Full(conj Body(conj Message(conj Fr Done)))).
Qed.
End Qz3234.

Module Qz3235.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdbd Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qzddd Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Import Qz3233 Qz2c04 Qz13d5.
Import Qz2c05 Qz2bf9 Qz3234.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem history_process_limit input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx dir plan:
history_read_seed sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_body process ->
FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals process)(strlit "bal_accounts")=Some(ValWord dir) ->
history_reads_within process dir(plan tx).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit Hit Ts Accounts.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(history_wrapper_limit input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & owner & log & buf & directory & floor & fence & first & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
destruct(returning_wrapper_process_catalog_within wrapper returned bs pl rows n bo arr owner log buf cell directory floor
msg ptr packet (plan owner) Mw Message Region Field Lo G
(withdrawal_catalog_within_same_frame call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C) R)
as(en & mid & frame & hp & top & Seen & _ & _ & _ & Tables & Scan).
assert(en=process)by exact(system_process_unique sys en process (proj1(path_mapped _ _ _ _ M At))
(reached_trans _ _ _ _ _ _ E Seen) Hit).
subst en.
destruct Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T & _).
rewrite Ts in T;injection T as <-.
destruct Scan as(h & parts & records & zones & Dir & _ & _ & _ & _ & _ & Reads).
pose proof(proj1(proj2 Dir))as Name;rewrite Accounts in Name;injection Name as <-.
exists h,parts,records,zones;auto.
Qed.
End Qz3235.

Module Qz3236.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1c3 Qzdfe Qz107e Qz8b7 Qzd4 Qz3 Qze11 Qz1393 Qz450 Qzd62 Qz4a Qze77 Qz23 Qz16ab Qz7ca Qz184 Qz18 Qz1da Qz36d Qze44 Qz139c Qz13a0 Qz2ac Qz5d5 Qz621 Qz13b4 Qze1 Qz26ea Qz81 Qz8b8 Qz54 Qz55 Qz3231 Qz3b4 Qze3 Qz5 Qzd0e Qz1e Qz13b1 Qz159 Qzddd Qz1c7 Qz13d3.
Import Qz3235 Qz2c04 Qz2c05 Qz118e.
Import Qz2bf9 Qz3234.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem history_open_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction dir plan:
history_read_seed sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord dir) ->
history_reads_within x dir(plan transaction).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Ac.
pose proof(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
pose proof Warm as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof C as(_ & _ & _ & _ & (_ & Account & _) & _).
pose proof(history_process_limit input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx directory plan SeedArea
D Out Site U P Cut Run S CellFit Body Ts0 Account)as Lim.
pose proof(history_scan_region process bs pl rows n bo arr tx log buf cell directory floor _
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ C) Lim)as Tight.
destruct(process_open_preserves_owned_within input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (plan tx) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs Tight Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.

pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(unique_system_preparation sys x after (path_code _ _ (proj1 Mo) _ _ Site)).
- exact(reached_trans _ _ _ _ _ _ X(child_tail_preparation_site x)).
- exact(reached_trans _ _ _ _ _ _ AtTail(child_tail_preparation_site after)). }
subst x.
pose proof Wa as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
rewrite Ts in Tx;injection Tx as <-.
destruct Ca as(h & parts & records & zones & Dir & _ & _ & _ & _ & _ & Reads).
pose proof(proj1(proj2 Dir))as NameAfter;rewrite Ac in NameAfter;injection NameAfter as <-.
exists h,parts,records,zones;auto.
Qed.
End Qz3236.

Module Qz3237.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1c3 Qzdfe Qz107e Qz8b7 Qzd4 Qz3 Qze11 Qz1393 Qz450 Qzd62 Qz4a Qze77 Qz23 Qz16ab Qz7ca Qz184 Qz18 Qz1da Qz36d Qze44 Qz139c Qz13a0 Qz2ac Qz5d5 Qz621 Qz13b4 Qze1 Qz26ea Qz81 Qz8b8 Qz54 Qz55 Qz3231 Qz3b4 Qze3 Qz5 Qzd0e Qz1e Qz13b1 Qz159 Qzddd Qz1c7 Qz13d3.
Import Qz3236 Qz2c05 Qz2c04 Qz118e.
Import Qz2bf9 Qz322f Qz3234 Qz2c39.
Import Qz111f.
Open Scope N_scope.

Lemma unrestricted_seed {F}(s:state 64 F)bo arr pl rows n bs cell:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
history_read_seed s (bounded_reads (fun _ _=>True)).
Proof.
intros S hp dir H A.
destruct(heap_read_seed s bo arr pl rows n bs cell S hp dir H A)as(h & ps & rs & zs & D & B & I & Lists).
exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(conj(B b len J)Logic.I).
- split;[intros r N R b len J;exact(conj(I r N R b len J)Logic.I)|].
intros ad A0 k;exact(resident_list_enlarge s (heap_reads hp) (bounded_reads (fun _ _=>True)hp) ad _ _
(fun b len P=>conj P Logic.I) (Lists ad A0 k)).
Qed.

Lemma bounded_read_limit {F}(s:state 64 F)dir tx area:
history_reads_within s dir (bounded_reads area tx) ->history_read_limit s dir(w2n tx).
Proof.
intros(h & ps & rs & zs & D & B & I & _);exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(proj1(B b len J)).
- intros r N R b len J;exact(proj1(I r N R b len J)).
Qed.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem history_header_and_area_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v area:
history_read_seed sys (bounded_reads area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
reached preparation x depth_prepare depth ->memory_globals depth=memory_globals x ->
reached depth_prepare depth dispatch_body dispatch ->state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended transaction /\
(forall directory,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord directory) ->
history_reads_within ended directory(bounded_reads area transaction)).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
pose proof(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_before input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.

pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(unique_system_preparation sys x after (path_code _ _ (proj1 Mo) _ _ Site)).
- exact(reached_trans _ _ _ _ _ _ X(child_tail_preparation_site x)).
- exact(reached_trans _ _ _ _ _ _ AtTail(child_tail_preparation_site after)). }
subst x.
pose proof Wa as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
rewrite Ts in Tx;injection Tx as <-.
pose proof Ca as(_ & _ & _ & _ & (_ & Ac & _) & _).
pose proof(history_open_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx directory (bounded_reads area) SeedArea
D Out Site U P Cut Run S CellFit AtTail Ts Ac)as Lim.
pose proof(history_scan_region after bs pl rows n bo arr tx log buf cell directory floor _
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ca) Lim)as Tight.
pose proof(child_tail_preparation_site after)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Prep (reached_trans _ _ _ _ _ _ Depth DepthDispatch))as Dispatch.
pose proof S as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(DispatchTime:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(reached_return_time _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.

pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->dispatch_order dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(reached_return_time _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(opened_slot_order_at_dispatch start after depth dispatch lower child _ M
(declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))
ltac:(lia) Layout Depth DepthData DepthDispatch).
destruct(frame_record_room child (proj1 Layout))as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168 (N.le_refl _))as SlotOrder.

pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ Prep Depth))as Md.
pose proof(f_equal fst DepthData:memory depth=memory after)as Mem.
pose proof(f_equal snd DepthData:globals depth=globals after)as Globals.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(rewrite Globals;exact(proj1(proj2 Layout))).
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
pose proof Wa as(hp0 & old & fresh & warm & Ptr & Ali & Hi & _).
assert(Top:heap_ptr_at depth hp0)by(unfold heap_ptr_at;now rewrite Globals).
pose proof(reached_domain _ _ _ _ Depth)as Domain.
pose proof(Qz7ca.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame after depth hp0 hp0).
{ constructor;try assumption;try now rewrite Globals.
- exact(conj(N.le_refl _)Hi).
- intros;now rewrite Mem. }
pose proof(owned_catalog_heap_frame_within after depth hp0 hp0 bs pl rows n bo arr tx log buf cell directory floor
msg fence first (bounded_reads area tx) owns Cover Ma Wa Tight Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Globals))as Kept.
destruct(catalog_message_within_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(bounded_reads area tx) depth dispatch DispatchFrame Kept)as(WarmE & Bound).
assert(Ready:system_recipient_inputs dispatch msg bs).
{ change(system_recipient_inputs(state_frame dispatch)msg bs);rewrite DispatchFrame;change(system_recipient_inputs depth msg bs).
unfold system_recipient_inputs,gas_cell in Recipient|-*;now rewrite Mem. }
assert(WarmHandle:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite DispatchFrame;change(message_warm_handle depth child msg).
unfold message_warm_handle,gas_cell in Handle|-*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(state_frame dispatch))(strlit "ev")=Some(ValWord child));now rewrite DispatchFrame).
assert(Dl:gas_cell dispatch child 112=Word msg)by(change(gas_cell(state_frame dispatch)child 112=Word msg);now rewrite DispatchFrame).
assert(Slot:leaf_table_slot dispatch msg 152 first).
{ change(leaf_table_slot(state_frame dispatch)msg 152 first);rewrite DispatchFrame.
change(leaf_table_slot depth msg 152 first).
destruct(FirstChild First)as[Dm F'];split;[now rewrite Domain|unfold gas_cell in F'|-*;now rewrite Mem]. }
destruct(history_dispatch_headers area input ctxt s0 k out sys dispatch ended v child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out (reached_trans _ _ _ _ _ _ After Dispatch) Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout) De Dl Ready WarmHandle SlotOrder Order ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
Cover WarmE Bound Slot U P Eval DispatchTime)as(Keep & h & endParts & endRecords & endZones & Dir & _ & _ & _ & _ & _ & Reads).
split;[exact Keep|intros d A].
pose proof(proj1(proj2 Dir))as Account;rewrite A in Account;injection Account as <-.
exists h,endParts,endRecords,endZones;auto.
Qed.

Theorem history_header_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
reached preparation x depth_prepare depth ->memory_globals depth=memory_globals x ->
reached depth_prepare depth dispatch_body dispatch ->state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended transaction.
Proof.
intros D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
exact(proj1(history_header_and_area_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v
_ (unrestricted_seed sys bo arr pl rows n bs cell S) D Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval)).
Qed.
End Qz3237.

Module Qz3238.
Import Qz2c05 Qz31f4.
Import Qz3226 Qz2c27.
Import Qz2c29.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qz1c09 Qz267a Qz3ae Qz318 Qz1b3 Qz1b4 Qz319 Qz2db Qz3ad Qz189a Qzf46 Qzf Qz1da Qz5be Qz7c1 Qz31e Qz81 Qz31d4 Qz306c Qz3ab Qz3b4 Qze3 Qz5.
Import Qz2ac Qz1051 Qz17c Qz107e Qz2e5 Qz2c04 Qz234d Qz114a Qz159 Qz670 Qz18 Qz54 Qz4f Qz31d5 Qze1 Qz1144 Qz118d Qzc08.
Import Qz2c1c Qz3224 Qz3075 Qz3068 Qz21ea Qz1833 Qz184b Qz46d Qz8b7 Qz1bc Qz2e4 Qz139d Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3225.

(* Directory and account-index cells lie below the current transaction.
   Undo can touch an inner storage table, but its header and arrays are
   above the transaction. The final output write starts higher still. *)
End Qz3238.

Module Qz3239.
Import Qz2c05 Qz31f4.
Import Qz129f.
Import Qz31df Qz2e4.
Import Qz31f8.
Import Qz30c9 Qz319a.
Import Qz1684.
Import Qz3226 Qz2c27.
Import Qz322d.
Import Qz2c29.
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
Import Qzd65 Qz22e9 Qz1c09 Qz1833 Qz21ab Qz182f Qz184b Qz2761 Qz8b7 Qz1e6f Qz167f Qz167d Qz1b4 Qz23 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2ac Qz81 Qz54 Qz22f1 Qz2485 Qz234d Qz306b Qz306d Qz3068 Qz306e Qz2e4 Qz5 Qz1e Qz159 Qz22e7.
Import Qz3225.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma receipt_history_restore {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->caller_table_links x ->
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
evaluate(epilogue_call,x)=(None,ep) ->
caller_table_links ep /\receipt_cache_owner ep bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
preserves_reservations x ep bs tx msg fence first /\
epilogue_protected x ep /\group_pass x ep log /\
exists ws item,live_cache x ws item /\live_cache ep ws item.
Proof.
intros M Bounds Links H Run.
pose proof H as(_ & _ & _ & address & lo & prior & _ & (rn & L & State) & _).
pose proof State as(_ & _ & _ & _ & (hp & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits) & _).
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Limits _ _ Reg))as Low.
enough(Parts:caller_table_links ep /\epilogue_protected x ep /\group_pass x ep log /\preserves_reservations x ep bs tx msg fence first).
{ destruct Parts as(Callee & High & Groups & Pass).
destruct(storage_head_epilogue x ep bs pl rows n bo arr tx log buf msg fence first frames M (proj1 Bounds) Low Run
High Groups Pass H)as(A & B).
exact(conj Callee(conj A(conj Pass(conj High(conj Groups B))))). }
destruct(epilogue_exit x ep (proj1 M) Run)as[Eq|(e & last & sw & Fe & Snap & Arg & W & Stop & Fl)].
{ split;[exact(caller_table_links_frame x ep Eq Links)|].
exact(conj(epilogue_frame x ep Eq)(conj(pass_frame x ep log Eq)(preserve_reservations_frame x ep _ _ _ _ _ Eq))). }
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf address msg fence first floor
Me (caller_table_links_frame x e Fe Links) Bounds
(rollback_live_frame x e bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first Fe
(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))) W)as(_ & LastLinks & High & Move & Groups).
split;[exact(caller_table_links_frame last ep Fl LastLinks)|].
split;[|split].
- exact(epilogue_trans x e ep (epilogue_frame x e Fe)(epilogue_trans e last ep High(epilogue_frame last ep Fl))).
- apply(pass_end x last ep log Fl).
intros b len extra A B Fit G.
destruct(Groups b len extra A B ltac:(intros p P;apply(Fit p);unfold heap_ptr_at in *;
rewrite (f_equal (@globals 64 F) Fe:globals e=globals x)in P;exact P)
(group_frame x e log b len extra Fe G))as(Next & Keep).
split;[exact Next|intros a I;rewrite Keep by exact I;now rewrite(f_equal (@memory 64 F) Fe:memory e=memory x)].
- exact(preserve_reservations_trans x e ep _ _ _ _ _ (preserve_reservations_frame x e _ _ _ _ _ Fe)
(preserve_reservations_trans e last ep _ _ _ _ _ Move (preserve_reservations_frame last ep _ _ _ _ _ Fl))).
Qed.


Import Qz3238 Qz2c1c Qz3075 Qz139d.
Import HostMemory.
End Qz3239.

Module Qz323a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd66 Qzc08 Qz159 Qz10e4.
Open Scope N_scope.

(* The catalog may use a different reservation for the message. Match
   rows by their actual bindings and retain both exclusion proofs. *)
Lemma message_reservation_join {F}(s:state 64 F)bs tx msg fence first other top
(base extra:word 64->N->Prop):
message_tables_owning s bs tx msg fence first base ->
message_tables_owning s bs tx msg other top extra ->
message_tables_owning s bs tx msg fence first (fun b len=>base b len \/extra b len).
Proof.
intros(h & os & fs & ws & H & A & Cap & BT & TF & FM & MF & FH & B & T & O & R & W & Group & ND & Bounds)
(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wr & G & _ & Fit).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Group r I)). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->instance_ready s hp r)
by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(bound_instance_list_unique s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(bound_instance_list_unique s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(bound_instance_list_unique s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst old fresh warm.
exists hp,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;split;[exact(proj1(proj1 Group r I))|].
intros b len c k [X|Y];[exact(proj2(proj1 Group r I)b len c k X)|exact(proj2(proj1 G r I)b len c k Y)].
- intros b len [X|Y];[exact(Bounds b len X)|exact(Fit b len Y)].
Qed.
End Qz323a.

Module Qz323b.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz20d6 Qz1f38 Qzd4 Qz17c Qz4e8 Qze09 Qze51 Qze29 Qz4a Qzde Qz11ce Qz18 Qz5d5 Qz621 Qze1 Qz81 Qzd66 Qze3 Qz5 Qzc08 Qz1e Qz889 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma cache_heap_words {F}(s t:state 64 F) tx bs world item:
witness_storage_cache s tx world item ->cache_placed s world bs ->w2n bs<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
witness_storage_cache t tx world item /\cache_placed t world bs.
Proof.
intros C (lo & hi & Min & Forest) Low D B W Keep.
split;[exact(witness_cache_word_frame s t tx tx world item C (N.le_refl _) D B W Keep)|].
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
destruct C as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia.
Qed.

Lemma after_delegation_cache {F}(start en s t:state 64 F)lower child bs tx msg fence first (owns:word 64->N->Prop) rv world item:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=panSem.Word msg ->reached dispatch_body en after_delegation_test s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
witness_storage_cache s tx world item ->cache_placed s world bs ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
message_tables_owning t bs tx msg fence first owns /\witness_storage_cache t tx world item /\cache_placed t world bs.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G C Place Run Time.
split;[exact(finished_dispatch_tables start en s t lower child bs tx msg fence first owns rv M B U P Root Ev Cells Fr Link At Reg G Run Time)|].
destruct G as(h & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(cache_heap_words s t tx bs world item C Place ltac:(lia) D Byte _ _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (after_delegation_test,s)
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root At)) ltac:(vm_compute;reflexivity) _ t Run).
- intros a _ End;change(w2n h<=scratchStart)in Max.
refine(final_dispatch_heap_word start en s t lower child msg rv a M B U P Root Ev Cells Fr Link At ltac:(lia) _ _ Run Time);
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qz323b.

Module Qz323c.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f0a Qz1f38 Qz3 Qz4a Qz2c2 Qz8b1 Qz23 Qze5c Qz3de Qze64 Qz18 Qz1da Qzddc Qz2ac Qz5d5 Qz26e8 Qzd78 Qze25 Qz81 Qz54 Qz323b Qzd66 Qz26dc Qz321 Qze3 Qz5 Qz1e Qze63 Qz159 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent guest_table.

Theorem quiet_launch_driver_owned_cache input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->message_tables_owning s bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log builder fence first) ->
quiet_system_message s child ->cache_placed s ws bs ->
witness_storage_cache s tx ws item ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached process_launch_tail s (function_body guestFn_frame_start)en /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail s driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
message_tables_owning head bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log builder fence first) /\
witness_storage_cache head tx ws item /\cache_placed head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run.
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(Tables:active_message_tables s bs pl rows n bo arr tx log builder msg fence first).
{ exact(narrow_message_tables s bs tx msg fence first owns
(message_table_regions bs pl rows n bo arr tx log builder fence first)(fun _ _ W=>or_introl W) Own). }
destruct(launch_driver_table_path input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first
D Prior Saved Site Time Active Tables Run)
as(en & mid & rv & head & last & out & Entry & Start & Body & Driver & Head & Drive & End & Live).
destruct(initialized_launch_record input ctxt s0 k lower s child D Prior Saved Site Time Active)
as(rec & Frame & Cur & Floor & Gap).
assert(Map:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ _ D)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Entry)as At.
assert(Empty:empty_word en).
{ exact(installed_frame_words input ctxt s0 k Qz1e.entry_call (function_body guestFn_frame_start)en
(strlit "evm_empty") D At ltac:(cbn;auto)). }
pose proof(f_equal (@globals _ _) Start:globals en=globals s)as Gl.
assert(Ev:active_child en child)by(unfold active_child;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite Start).
pose proof Own as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(quiet_start_keeps_witness_cache en mid child rec rv tx ws item
M Empty Ev Rec Frame Floor Gap Q Bound
(witness_cache_state_frame s en tx ws item Start Cache) Body)as(Cached & _ & Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|
split;[exact Drive|split;[exact End|]]]]].
change(message_tables_owning(state_frame head)bs tx msg fence first owns /\
witness_storage_cache(state_frame head)tx ws item /\cache_placed(state_frame head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite Gl;exact Hp).
split.
- destruct(quiet_start_table_words en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys & Keep).
change(message_tables_owning mid bs tx msg fence first owns).
apply(owned_message_tables_frame en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact He.
+ lia.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros a Limit;apply Keep;destruct Frame as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
* intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
* intro Eq;subst a;rewrite frame_slot_offset in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:cache_placed en ws bs)by(change(cache_placed(state_frame en)ws bs);now rewrite Start).
pose proof(witness_cache_state_frame s en tx ws item Start Cache)as Ce.
refine(proj2(cache_heap_words en mid tx bs ws item Ce Pe ltac:(lia) Dom Byte _ (fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.
End Qz323c.

Module Qz323d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz8b7 Qzd4 Qz1edc Qzdf7 Qz2e5 Qzd66 Qz670 Qzc08 Qz8f2 Qz10e4 Qzc0d.
Open Scope N_scope.

Lemma system_head_cache_prefix {F}(head:state 64 F) world item kb bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
let s:=initial_frames head in
message_tables_owning head bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log builder fence first) ->
witness_storage_cache head tx world item ->cache_placed head world bs ->
sourceBase<=w2n world ->w2n kb+32<=w2n world ->storage_key_order bs tx ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
cache_prefix s world item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder s Group Cache Place Base Small (Lo & Hi) Gap.
assert(Post:message_tables_owning s bs tx msg fence first (cache_ownership world item bs pl rows n bo arr tx log builder fence first)).
{ exact(owned_message_same_data head s bs pl rows n bo arr tx log builder msg fence first _ (fun _ _ W=>or_introl W) Group eq_refl eq_refl eq_refl). }
pose proof Post as(h & old & fresh & warm & Ptr & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds).
pose proof Cache as(_ & (_ & Slot) & _ & Room & R).
destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
apply(cache_owned_return s world item kb bs pl rows n bo arr tx log builder msg fence first).
- exists h;refine(conj Ptr(conj Al(conj Cap(conj Base _)))).
exact(cache_regions_frame head s tx h world item Cache ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- intros b len J;unfold segment_apart;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Gap b len Seg);lia.
- intros b len J;unfold segment_apart;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(reusable_segment_above_address head tx item b len(fresh_instance_is_reusable _ _ _ R)Seg);lia.
- exists h,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _ (conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(Ready & Apart).
exact(conj(fresh_instance_is_reusable _ _ _ Ready)Apart).
Qed.
End Qz323d.

Module Qz323e.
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
Import Qzc09 Qz1f0a Qz1f38 Qz1f4f Qz8b7 Qz1684 Qz3d1 Qzd52 Qzdf7 Qz2e5 Qz22f1 Qz3068 Qz30b4 Qz323d Qzd66 Qz60b Qz670 Qzc08 Qz8f2 Qzc0d.
Open Scope N_scope.
Import ListNotations.

Theorem system_storage_head {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first world item address:
let s:=initial_frames head in
root_structure s ->beacon_packet_fields head ->
message_tables_owning head bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) ->
witness_storage_cache head tx world item ->cache_placed head world bs ->
sourceBase<=w2n world ->storage_key_order bs tx ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
cache_record_gaps bs tx msg item ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
w2n log<=w2n tx ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
forall ev rec tail,current_chain s ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail).
Proof.
intros s Root Fields Group Cache Place Base Order Gap Records Journal End Live ev rec tail Chain.
pose proof(system_head_cache_prefix head world item (n2w 0) bs pl rows n bo arr tx log buf msg fence first
Group Cache Place Base ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia) Order Gap)as Prefix.
refine(storage_head_bounded head bs pl rows n bo arr tx log buf msg fence first world item (n2w 0) address
Root Fields _ Prefix _ Records Journal End Live ev rec tail Chain).
- intros b len Seg;exact(proj2(instance_span head tx item b len (proj2(proj2(proj2(proj2 Cache)))) Seg)).
- exact Place.
Qed.
End Qz323e.

Module Qz323f.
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
Import Qz1f0a Qz1f38 Qz1736 Qz1f4f Qz8b7 Qzd4 Qz3d1 Qz8b1 Qzd52 Qz1da Qzdf7 Qz2e5 Qz5d5 Qzd78 Qz81 Qz54 Qz22f1 Qz323c Qz3068 Qz323e Qzd66 Qz321 Qz60b Qz5 Qz1700 Qz670 Qzc08 Qz1e Qzc0d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem quiet_launch_storage input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->message_tables_owning s bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) ->
quiet_system_message s child ->cache_placed s ws bs ->
witness_storage_cache s tx ws item ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
sourceBase<=w2n ws ->storage_key_order bs tx ->
cache_record_gaps bs tx msg item ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
exists head last out,reached process_launch_tail s driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
witness_storage_cache head tx ws item /\
forall address,launch_rollback_seed head tx log address ->
root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run Base Order Gaps Journal.
destruct(quiet_launch_driver_owned_cache input ctxt s0 k lower s t child bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item
D Prior Saved Site Time Active Own Quiet Place Cache Run)
as(en & mid & rv & head & last & out & Entry & Body & Driver & Drive & End & Group & Cached & Pl).
exists head,last,out;split;[exact Driver|split;[exact Drive|split;[exact End|split;[exact Cached|]]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Before & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(beacon_live_init bs pl rows n bo arr tx log buf address msg fence first (w2n tx) head _
Group (fun _ _ H=>or_introl H) ltac:(lia) Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(system_storage_head head bs pl rows n bo arr tx log buf msg fence first ws item address
Root Fields Group Cached Pl Base Order (fun b len Seg=>proj1(Gaps b len Seg)) Gaps Journal ltac:(lia)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n tx) head (initial_frames head) eq_refl Live)
ev rec tail Chain).
Qed.
End Qz323f.

Module Qz3240.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd65 Qz1f0a Qz1c13 Qzd66 Qze97 Qzf0d Qz181a Qz159 Qz10e4.
Open Scope N_scope.

(* Before dispatch has touched the message tables, the active group
   certifies the stronger row invariant. Match the three lists by their
   slots to retain all regions protected by the runtime group. *)
Lemma message_recover_ownership {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first owns ->
message_tables_owning s bs tx msg fence first owns.
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
(hp & old & fresh & warm & Ptr & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->reusable_instance_ready s hp r).
{ intros r I;exact(fresh_instance_is_reusable s hp r (proj1(proj1 Group r I))). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)
by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(reusable_rows_unique s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(reusable_rows_unique s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(reusable_rows_unique s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst os fs ws.
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _ (conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;exact(conj(proj1(proj1 Group r I))(proj2(proj1 G r I))).
Qed.

Lemma message_cache_ownership {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first world item kb:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix s world item kb bs pl rows n bo arr tx log builder msg fence first ->
message_tables_owning s bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log builder fence first).
Proof.
intros Active Prefix.
exact(message_recover_ownership s bs pl rows n bo arr tx log builder msg fence first _ Active
(cache_owns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix)).
Qed.
End Qz3240.

Module Qz3241.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8c3 Qz662 Qz1c09 Qz20d6 Qz1f38 Qz8b7 Qzd4 Qz17c Qz1 Qzd5e Qz18 Qz15c7 Qzd5d Qz54 Qz5 Qz670 Qzc08 Qz889 Qz11bd Qz6a5 Qz159 Qzd60 Qz8c5 Qzc0d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import Qz8d5 Qz6aa Qz3.
Definition address_mark_run {F}(s t:state 64 F):=
evaluate(mark_read_call 8 "addr",s)=(None,t) \/
exists ret,evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t).

(* A recipient may be in the decoded input or in a freshly reserved
   delegated address buffer. Only the aligned query words are needed. *)
Definition cache_query (bs addr:word 64)(extra:word 64->N->Prop):=
(96<=w2n addr /\w2n addr+20<=w2n bs) \/
(w2n addr+20<=dimword 64 /\
forall x,query_words addr 20 x ->exists b l,extra b l /\contained_word b l x).

Section Reserve.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
Local Abbreviation all_regions := (fun b k=>regular b k \/extra b k).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf).

Lemma layout_with_regular (s:state 64 F):
layout extra s ->layout all_regions s.
Proof.
intros(G & Fit & Apart);split;[exact G|split].
- destruct G as(h & _ & _ & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros hp H b k [R|X];[|exact(Fit hp H b k X)].
unfold heap_ptr_at in H;rewrite P in H;injection H as <-;exact(Bound b k R).
- intros hp old fresh H Bl Tr Gr r I b k c l [R|X];[exact(proj2(proj1 Gr r I)b k c l R)|exact(Apart hp old fresh H Bl Tr Gr r I b k c l X)].
Qed.

Lemma mark_reserved_address (s t:state 64 F) addr:
mapped s ->layout extra s ->
cache_query bs addr extra ->has_word s(strlit "addr")addr ->address_mark_run s t ->
layout extra t /\owns_kept all_regions s t.
Proof.
intros M Layout Query Addr Run.
pose proof(proj1 Layout)as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
assert(Site:exists (block:bool) row tab en fin rv,
List.In row(if block then block_rows++[account_index_table] else tx_rows) /\
record_key_size row=20 /\gas_cell s (if block then bs else tx)(record_offset row)=Word tab /\
has_word en(strlit "t")tab /\has_word en(strlit "key")addr /\has_word en(strlit "value")(n2w 1) /\
state_frame en=state_frame s /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin).
{ destruct Run as[TxRun|(ret & BlockRun)].
- set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item)addr (proj1 M) Ts Slot Addr TxRun)
as(en & fin & rv & E).
exists false,row,(table_address item),en,fin,rv;exact(conj Member(conj eq_refl(conj(proj2 Slot)E))).
- assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot BlockRun)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
exists true,account_index_table,(table_address item),en,fin,rv.
exact(conj Member(conj eq_refl(conj(proj2 Slot)(conj T(conj K(conj V(conj Entry(conj Body Exit)))))))). }
destruct Site as(block & row & tab & en & fin & rv & Member & Width & Slot & T & K & V & Entry & Body & Exit).
assert(Ge:layout all_regions en).
{ change(layout all_regions(state_frame en));rewrite Entry;exact(layout_with_regular s Layout). }
assert(Se:gas_cell en (if block then bs else tx)(record_offset row)=Word tab)
by(change(gas_cell(state_frame en)(if block then bs else tx)(record_offset row)=Word tab);rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Room:w2n addr+20<=dimword 64)by(destruct Query as[[_ U]|[U _]];lia).
assert(Cover:forall x,query_words addr 20 x ->exists b l,all_regions b l /\contained_word b l x).
{ intros x Q;destruct Query as[(Low & High)|(_ & Extra)].
2:{ destruct(Extra x Q)as(b & l & R & C);exists b,l;exact(conj(or_intror R)C). }
destruct(preblock_query_covered bs pl rows n log bo arr builder tx addr 20 Low High Fit x Q)as(b & l & R & C).
exists b,l;exact(conj(or_introl R)C). }
destruct(ordinary_record_set bs pl rows n bo arr tx log buf all_regions en fin block row tab addr (n2w 1) rv
Ge Member Se Me T K V ltac:(rewrite Width;lia) ltac:(rewrite Width;exact Cover) Body)as(Done & Words).
- split.
+ change(layout extra(state_frame t));rewrite Exit.
destruct Done as(G & Range & Away);split;[exact G|split].
* intros h P b l X;exact(Range h P b l(or_intror X)).
* intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
+ intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Reserve.

Lemma mark_cache_address {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item addr (extra:word 64->N->Prop):
(forall b len,cache_regions ws item b len ->extra b len) ->
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
witness_storage_cache s tx ws item ->cache_placed s ws bs ->
cache_query bs addr extra ->has_word s(strlit "addr")addr ->address_mark_run s t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
witness_storage_cache t tx ws item /\cache_placed t ws bs.
Proof.
intros Incl M Layout Cache Place Query Key Run.
destruct(mark_reserved_address bs pl rows n bo arr tx log buf extra s t addr M Layout Query Key Run)as(Next & Keep).
assert(Keys:memaddrs t=memaddrs s /\be t=be s /\FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ destruct Run as[R|(ret & R)];destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _);refine(conj D(conj B _)).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(mark_read_call 8 "addr",s)(proj1 M)ltac:(vm_compute;reflexivity) _ t R).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(function_body guestFn_record_pre_state_read,s)(proj1 M)ltac:(vm_compute;reflexivity) _ t R). }
destruct Keys as(Dom & Byte & Gl).
split;[exact Next|split].
- refine(cache_regions_frame s t tx tx ws item Cache (N.le_refl _) Gl Dom Byte _).
+ intros p k a J C;exact(Keep p k a(or_intror(Incl _ _ J))C).
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp & _ & _ & Ptr & _).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz3241.

Module Qz3242.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd64 Qzd65 Qz1c09 Qz1c13 Qz20d6 Qz1f38 Qzd4 Qz11ce Qz1321 Qz670 Qzc08 Qz159 Qzddd Qzc0d.
Open Scope N_scope.

Lemma message_block_projection {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder.
Proof.
intros(hp & old & fresh & warm & H & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh;split;[exact H|split;[exact Al|split;[exact Cap|split;[exact BT|split;[lia|]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|]]]].
split;[rewrite map_app in ND;exact(NoDup_app_remove_r _ _ ND)|].
split;[|intros b k O;exact(Bounds b k(or_introl O))].
split.
- intros x X;destruct(proj1 Group x (in_or_app _ _ _ (or_introl X)))as(R & Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
- intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
Qed.

Lemma prefix_table_heap_frame {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
table_heap_frame x y hp stop ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C [H Ptr Al Bounds Bs Ts D B Keep] Ws.
pose proof C as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
+ exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame x y hp stop ws item Ready (proj1 Bounds) Ws D B _).
intros base len a R W;apply Keep.
pose proof(cache_regions_fit x hp ws item Low Ready base len R);unfold contained_word in W;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds Bs Ts D B _).
intros a Cell;apply Keep;exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Lemma placed_cache_frame {F}(s t:state 64 F) hp stop tx bs ws item:
table_heap_frame s t hp stop ->w2n tx<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
witness_storage_cache s tx ws item ->cache_placed s ws bs ->w2n bs<=w2n tx ->
witness_storage_cache t tx ws item /\cache_placed t ws bs.
Proof.
intros [H Ptr Al Bounds Bs Ts D B Keep] Limit W Ready (lo & hi & Min & Forest) Low.
split.
- refine(witness_cache_word_frame s t tx tx ws item Ready (N.le_refl _) D B W _).
intros;apply Keep;lia.
- pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
destruct Ready as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia.
Qed.
End Qz3242.

Module Qz3243.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd65 Qz8b7 Qz15c7 Qz3242 Qzd66 Qzc08 Qz159 Qz10e4.
Open Scope N_scope.

(* Project just the block and transaction rows, keeping the extra
   reservation so that the ordinary address and code proofs apply. *)
Lemma message_mark_reservation {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first (owns:word 64->N->Prop):
(forall b k,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b k ->owns b k) ->
message_tables_owning s bs tx msg fence first owns ->
ordinary_mark_layout bs pl rows n bo arr tx log buf owns s.
Proof.
intros Incl (hp & old & fresh & warm & Ptr & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds).
set(regular:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Group:instance_group s hp regular ((old++fresh)++warm)).
{ split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R & Clear).
split;[exact R|intros b k c len J;exact(Clear b k c len(Incl _ _ J))]. }
split.
- apply(message_block_projection s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj Group(conj ND _))))))))))))))).
intros b len O;exact(Bounds b len(Incl _ _ O)).
- split.
+ intros h H b len O;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;exact(Bounds b len O).
+ intros h os fs H O F' Other r I b k c len X.
assert(Sub:instance_group s hp regular (old++fresh)).
{ split.
- intros x J;apply(proj1 Group);apply in_or_app;now left.
- intros x y X0 Y;apply(proj2 Group);apply in_or_app;now left. }
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs regular _ Bl Tr Sub O F' Other)as(<- & <-).
exact(proj2(proj1 G r(in_or_app _ _ _ (or_introl I)))b k c len X).
Qed.
End Qz3243.

Module Qz3244.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdef Qz1c09 Qz20d6 Qz1f38 Qzd4 Qz3 Qz17c Qz18 Qz15c7 Qz1ddf Qz3241 Qz5 Qz670 Qzc08 Qz889 Qz8f2 Qzc0d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Lemma system_cache_code {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item rv (extra:word 64->N->Prop):
(forall b len,cache_regions ws item b len ->extra b len) ->
let key:=block_key_address bs in
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
witness_storage_cache s tx ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len -> w2n b+len<=w2n bs \/w2n key+64<=w2n b) ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
witness_storage_cache t tx ws item /\cache_placed t ws bs.
Proof.
intros Incl key M Layout Cache Place Gap K Low High Run.
pose proof(layout_with_regular bs pl rows n bo arr tx log buf extra s Layout)as Full.
destruct(ordinary_code_lookup bs pl rows n bo arr tx log buf _ s t rv M Full
(or_introl(active_key_region bs pl rows n bo arr tx log _)) K Low High Run)as(Done & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- destruct Done as(G & Range & Away);split;[exact G|split].
+ intros h P b l X;exact(Range h P b l(or_intror X)).
+ intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
- pose proof Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
+ refine(cache_regions_frame s t tx tx ws item Cache (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(function_body guestFn_get_code,s)(proj1 M)ltac:(vm_compute;reflexivity) _ t Run).
* intros b len a J C;apply(Keep b len a(or_intror(Incl _ _ J))C).
fold key;destruct C as[L R];destruct J as[(-> & ->)|Seg];[lia|specialize(Gap b len Seg);lia].
+ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp & _ & _ & Ptr & _).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep (n2w 88)(w2n bs+80-88)a).
* left;left;right;right;right;right;right;split;reflexivity.
* unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
* fold key;lia.
Qed.
End Qz3244.

Module Qz3245.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzde3 Qz1c09 Qz20d6 Qz1f38 Qz8d7 Qz8b7 Qzd4 Qz3 Qz17c Qz1edc Qze2e Qz15c7 Qz15c8 Qz5d5 Qze1 Qz81 Qz11c8 Qzc54 Qze3 Qz5 Qzc08 Qz1e Qz889 Qz10e4 Qzcee Qzd14 Qzc0d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem system_cache_witness input ctxt s0 k sys s t rv lower bs pl rows n bo arr tx log buf ws item (extra:word 64->N->Prop):
(forall b len,cache_regions ws item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
witness_cache_after_workspaces start ws ->witness_storage_cache s tx ws item ->cache_placed s ws bs ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
witness_storage_cache t tx ws item /\cache_placed t ws bs.
Proof.
intros Incl D start Sys At U P Layout (Sp & _ & _ & nib & K & Low) Cache Place Run Cut.
pose proof Layout as((hp & old & fresh & Ptr & Al & Hi & BT & TH & _ ) & Bounds & _).
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Site)as C.
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ s D Sys At)K)as Nib.
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a A B;apply(witness_word_kept s t a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib a lower rv D Site Ptr Hi B Nib ltac:(lia) ltac:(lia) U P Run Cut). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- destruct(returning_marked_heap_floor after_block_read s t(w2n hp)rv C eq_refl eq_refl eq_refl
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
pose proof(active_witness_return input ctxt s0 k sys s t lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) rv
D Sys At U P (proj1 Layout) ltac:(lia) Run Cut)as Group.
refine(ordinary_mark_layout_older s t bs pl rows n bo arr tx log buf _ hp next Layout Group Ptr H ltac:(lia) Dom Byte _).
intros;apply Keep;lia.
- split.
+ refine(cache_regions_frame s t tx tx ws item Cache (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(after_block_read,s)C ltac:(vm_compute;reflexivity) _ t Run).
* intros b len a J [L R];pose proof(Bounds hp Ptr b len(Incl _ _ J))as(_ & _ & Bound).
apply Keep;[|lia]. destruct J as[(-> & _)|Seg];[lia|].
pose proof(reusable_segment_above_address s tx item b len(fresh_instance_is_reusable _ _ _ Ready)Seg);lia.
+ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia.
Qed.
End Qz3245.

Module Qz3246.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c09 Qz1f38 Qz8d7 Qz3 Qz1 Qz23 Qz18 Qz15c7 Qz2ac Qz5d5 Qzcdb Qz81 Qz8b8 Qz11c8 Qz54 Qz3241 Qz3245 Qze3 Qz5 Qz1e Qzc0d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem system_cache_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf ws item target rv (extra:word 64->N->Prop):
(forall b len,cache_regions ws item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra st ->
witness_cache_after_workspaces start ws ->witness_storage_cache st tx ws item ->cache_placed st ws bs ->
has_word st(strlit "addr")target ->cache_query bs target extra ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
witness_storage_cache last tx ws item /\cache_placed last ws bs.
Proof.
intros Incl D start Sys Site U P Layout Work Cache Place Addr Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
set(Packet:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf extra u /\
witness_storage_cache u tx ws item /\cache_placed u ws bs).
assert(G:Packet st)by exact(conj Layout(conj Cache Place)).
change(Packet last).
destruct(block_lookup_frame_reached_read _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(Packet(state_frame last));rewrite Eq;exact G.
- assert(MarkG:Packet en)by(change(Packet(state_frame en));rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct MarkG as(L & C & B).
pose proof(mark_cache_address en fin bs pl rows n bo arr tx log buf ws item target extra Incl Me L C B Query Key (or_intror(ex_intro _ v Mark)))as Fin.
assert(Gw:Packet before)by(change(Packet(state_frame before));rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Run,Read in End;cbn[snd]in End.
destruct Gw as(Lw & Cw & Bw).
change(Packet(state_frame last));rewrite Exit.
exact(system_cache_witness input ctxt s0 k sys before done_ rv lower bs pl rows n bo arr tx log buf ws item extra Incl
D Sys(reached_trans _ _ _ _ _ _ Site AtW)U P Lw Work Cw Bw Read ltac:(lia)).
Qed.
End Qz3246.

Module Qz3247.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz8c3 Qzd64 Qzddb Qz1c09 Qz20d6 Qz1f38 Qz8b7 Qzd4 Qz3 Qz17c Qzde6 Qz1 Qz450 Qzcbf Qz23 Qzcca Qz11ce Qz18 Qze1c Qz15c7 Qz15c8 Qz2ac Qz5d5 Qz8eb Qz81 Qz8b8 Qz11c8 Qz54 Qz3244 Qz3246 Qz3241 Qz679 Qz26dd Qze3 Qz5 Qzc08 Qz1e Qz889 Qz8f2 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem reserved_address_cache input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev (extra:word 64->N->Prop):
(forall b len,cache_regions world item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra ex ->
has_word ex(strlit "addr")target ->cache_query bs target extra ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra ef /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros Incl D start At SiteEx U P Time Bs Lo EndTx Work Cached Placed Gap Init KeyEx Query Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(declaration_base _ _ _ D)as Bs0.
pose proof(path_mapped _ _ _ _ Ms SiteEx)as Mex.
destruct(ext_return_code_memory _ _ _ _ target ev(reached_root _ ex)(proj1 Mex) KeyEx Call)
as(mark & after & result & value & lookup & codefin & cv & Addr & Frame & Mark & AfterAt & After & Site & Code & CodeKey & Ef & Credit & Slice & Memory & Carry).
set(Packet:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf extra u /\
witness_storage_cache u tx world item /\cache_placed u world bs).
assert(Step:forall x y,mapped x ->Packet x ->has_word x(strlit "addr")target ->
evaluate(mark_read_call 8 "addr",x)=(None,y) ->Packet y).
{ intros x y Mx (L & C & Q) A R.
exact(mark_cache_address x y bs pl rows n bo arr tx log buf world item target extra Incl Mx L C Q Query A (or_introl R)). }
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Frame;exact Mex).
assert(Pm:Packet mark)by(change(Packet(state_frame mark));rewrite Frame;exact(conj Init(conj Cached Placed))).
pose proof(Step mark after Mm Pm Addr Mark)as Pa.
pose proof(mapped_preserved _ _ _ _ Mark Mm)as Ma.
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent2 & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
assert(Result:Packet result).
{ destruct(optional_mark_branches _ _ after result target value AfterAt (proj1 Ma) AddrA After)
as[Hit|(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final)].
- change(Packet(state_frame result));rewrite Hit;exact Pa.
- assert(M2:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(P2:Packet second)by(change(Packet(state_frame second));rewrite Entry;exact Pa).
destruct(Step second st M2 P2 SecondAddr Second)as(Layout & Ready & Place).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent2 & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as Tst;rewrite Call,Read in Tst;cbn[snd]in Tst.
change(Packet(state_frame result));rewrite Final.
exact(system_cache_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf world item target rv extra Incl
D At (reached_trans _ _ _ _ _ _ SiteEx St) U P Layout Work Ready Place AddrS Query Read ltac:(lia)). }
destruct Result as(Lr & Cr & Pr).
pose proof(proj1 Lr)as Gr.
pose proof Gr as(hp2 & old2 & fresh2 & Ptr2 & Al2 & Hi2 & Fit2 & TFit2 & B2 & _).
destruct(Memory hp2 Mex Ptr2 Hi2)as(next & Hn & Span2 & Ts2 & Dom & Byte & Keep).
pose proof(reached_trans _ _ _ _ _ _ SiteEx Site)as SiteM.
pose proof(reached_trans _ _ _ _ _ _ At SiteM)as CodeAt.
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M Bs0 CodeAt Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B2,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1 Ms) eq_refl SiteM)). }
assert(Gl:active_block_transaction_tables lookup bs pl rows n bo arr tx log (BuilderKeyBuffer buf)).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp2 next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At SiteM)as(owner2 & B3 & Buf).
pose proof Gl as(h3 & o3 & f3 & _ & _ & _ & _ & _ & BG & _);rewrite BG in B3;injection B3 as <-.
pose proof(ordinary_mark_layout_older result lookup bs pl rows n bo arr tx log buf _ hp2 next Lr Gl Ptr2 Hn (proj1 Span2) Dom Byte (fun a _ H=>Keep a H))as Ll.
assert(W:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms) system_keeps_cache_pointer SiteM)).
rewrite(run_keeps_key _ _ (proj1 decoder_keeps_ws) (after_account_mark(function_body guestFn_get_account_optional),after)
(proj1 Ma) ltac:(vm_compute;reflexivity) _ result After).
symmetry;exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms) system_keeps_cache_pointer (reached_trans _ _ _ _ _ _ SiteEx AfterAt))). }
assert(Cl:witness_storage_cache lookup tx world item).
{ refine(witness_cache_word_frame result lookup tx tx world item Cr (N.le_refl _) Dom Byte W _).
intros;apply Keep;lia. }
assert(Pl:cache_placed lookup world bs).
{ destruct Pr as(lo & hi & Min & Forest).
pose proof Forest as(tab0 & _ & _ & _ & _ & Eq & End & _).
pose proof Cr as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame result lookup world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia. }
pose proof(system_cache_code lookup codefin bs pl rows n bo arr tx log buf world item cv extra Incl (path_mapped _ _ _ _ M CodeAt)
Ll Cl Pl Gap Buf Lo EndTx Code)as Fin.
change(Packet(state_frame ef));rewrite Ef;exact Fin.
Qed.

Theorem system_address_cache input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)ex ->
has_word ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)ef /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros D start At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key Low High Call.
exact(reserved_address_cache input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev
(cache_regions world item) (fun _ _ H=>H) D At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key
(or_introl(conj Low High)) Call).
Qed.
End Qz3247.

Module Qz3248.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz662 Qz1f0a Qz1f38 Qz8b7 Qz3 Qz1 Qze31 Qze41 Qz44f Qzdf7 Qz5d5 Qz621 Qz81 Qz8b8 Qz11c8 Qzd65 Qz1c09 Qz3241 Qz3243 Qz3247 Qzd66 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qzd60 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_reserved_cache input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
(forall b len,cache_regions world item b len ->owns b len) ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->
reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning ex bs tx msg fence first owns ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo & EndTx).
destruct(dispatch_ext_code_words input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns
Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post & Keep).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(message_mark_reservation ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(reserved_address_cache input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl
D At Hit U P ltac:(lia) Bs Lo EndTx Work Cached Placed Gap Layout Key (or_intror(conj Room Q)) Run)as(_ & Ready).
exact(conj Post(conj Keep Ready)).
Qed.

Theorem dispatch_recipient_cache input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->
reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning ex bs tx msg fence first owns ->
has_word ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo & EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A.
destruct(preblock_query_covered bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia) a A)as(b & len & R & C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(dispatch_reserved_cache input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns
D (fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O) At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia) Q Run).
Qed.
End Qz3248.

Module Qz3249.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import Qz1f0a Qz1f38 Qz8b7 Qz3 Qz1 Qze0b Qze2a Qzd62 Qz44f Qz23 Qz18 Qzdf7 Qz2ac Qz5d5 Qz621 Qze1e Qz81 Qz11c8 Qz54 Qz3248 Qzd66 Qze3 Qz5 Qzc08 Qz1e Qz9a6 Qz8f2 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Theorem delegated_code_cache input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let builder:=BuilderKeyBuffer buf in
let base:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
let owns:=add_interval base key stop in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start world ->witness_storage_cache warmed tx world item ->cache_placed warmed world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\
message_tables_owning post bs tx msg fence first owns /\witness_storage_cache post tx world item /\cache_placed post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(dispatch_reserved_cache input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns
D (fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O)) Sys Active (reached_trans _ _ _ _ _ _ At Entry) U P Time Bs Order Floor Work Cache Place Away G eq_refl
ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as(End & _ & Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End Qz3249.

Module Qz324a.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f0a Qz1f38 Qzdfe Qz8b7 Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qze31 Qze05 Qz870 Qz3e4 Qze18 Qz44f Qz4a Qzde Qz23 Qz184 Qz18 Qzdf7 Qz2ac Qz5d5 Qze01 Qz621 Qze1 Qz81 Qz11c8 Qz54 Qz3248 Qzd66 Qzdc9 Qze3 Qz5 Qz670 Qzd0e Qzc08 Qz1e Qz8f2 Qz8c4 Qzdc8 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent guest_table.

Theorem dispatch_guard_cache input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->
message_warm_handle en child msg ->system_recipient_inputs en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start world ->witness_storage_cache en tx world item ->cache_placed en world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning en bs tx msg fence first owns ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
exists gate z,reached dispatch_body en delegation_guard_tail gate /\
evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),z) /\state_frame ended=state_frame z /\
message_warm_handle gate child msg /\message_tables_owning gate bs tx msg fence first owns /\
witness_storage_cache gate tx world item /\cache_placed gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _)
(proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & At & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _).
rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some(
[(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))
by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv
(proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) At Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Prefix:state_frame ex=state_frame en)by now rewrite Frame,Eq.
assert(Gx:message_tables_owning ex bs tx msg fence first owns)
by(change(message_tables_owning(state_frame ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:witness_storage_cache ex tx world item)
by(change(witness_storage_cache(state_frame ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:cache_placed ex world bs)by(change(cache_placed(state_frame ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
destruct(dispatch_recipient_cache input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val
D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia) ltac:(lia) Call)
as(Ge & Word & Ce & Pe).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
destruct(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)
as(gate & z & Gate & _ & Gp & R & Z).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Gate));exact Ev.
- split;unfold gas_cell;rewrite Obs;try assumption.
+ right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+ left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:state_frame gate=state_frame ef)by now rewrite Gp,FramePost.
change(message_tables_owning(state_frame gate)bs tx msg fence first owns /\
witness_storage_cache(state_frame gate)tx world item /\cache_placed(state_frame gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End Qz324a.

Module Qz324b.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz662 Qzd4 Qz1 Qze0b Qzaa3 Qze22 Qz4a Qzde Qz184 Qz18 Qze1f Qz81 Qz54 Qzd66 Qz5 Qz670 Qze55.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* A protected segment may follow the table header. Use the actual
   setter footprint for the warm branch and the fee slot for the cold fee. *)
Theorem finished_warming_owned {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
pose proof G as(h & _ & _ & _ & _ & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ranges).
change(w2n h<=scratchStart)in Hi.
set(P:=fun s:state 64 F=>forall b len a,owns b len ->contained_word b len a ->memory s a=memory copied a).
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
specialize(Ranges b len Seen)as(_ & _ & Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
destruct(warm_message_words u v child tab key bs tx msg fence first owns Mu Ku Eu Su Vu Gu Bs Tx Reg Fit Query Heat)
as(_ & _ & Keep).
rewrite(Keep a);[exact(Before b len a Seen Cell)|left;exists b,len;exact(conj Seen Cell)].
Qed.
End Qz324b.

Module Qz324c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f0a Qz1c09 Qz20d6 Qz1f38 Qz8b7 Qzd4 Qz17c Qze11 Qz1 Qze10 Qze0b Qze2a Qzaa3 Qzd62 Qzde Qze50 Qz184 Qz18 Qz2ac Qz3d2 Qzd5d Qz81 Qz54 Qz324b Qzd66 Qzdc9 Qze3 Qz5 Qz670 Qzc08 Qz889 Qz159 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma warm_delegation_cache {F}(gate copied last:state 64 F) child bs pl rows n bo arr tx log buf msg fence first world item key stop:
let base:=cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base key stop in
mapped gate -> frame_record child -> message_tables_owning gate bs tx msg fence first base ->
message_warm_handle gate child msg -> witness_storage_cache gate tx world item ->cache_placed gate world bs ->
reached delegation_guard_tail gate dispatch_copy_rest copied ->has_word copied(strlit "daddr")key ->
aligned 3 key ->w2n key+24<=w2n stop ->delegation_copy_observation gate copied key stop ->
message_tables_owning copied bs tx msg fence first owns ->evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
witness_storage_cache warmed tx world item /\cache_placed warmed world bs.
Proof.
intros base owns Mg Fr Group Handle Cache Place Where Key Al Gap Copy Gc Rest.
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)
as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)
by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(finished_warming_owned copied last child tab key bs tx msg fence first owns
Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;left;auto) ltac:(left;left;left;right;auto)
(or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & WarmKeep).
exists warmed,fin;split;[exact Warm|split;[exact Tail|split;[exact Eq|split;[exact Kw|split;[exact Gw|]]]]].
pose proof(reached_trans _ _ _ _ _ _ Where Warm)as Site.
destruct Copy as(Hp & _ & Keep).
destruct Group as(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Both:forall b len a,base b len ->contained_word b len a ->memory warmed a=memory gate a).
{ intros b len a R C;rewrite(WarmKeep b len a(or_introl R)C).
apply Keep;left;pose proof(proj2(proj2(Fit b len R)));unfold contained_word in C;lia. }
split.
- refine(cache_regions_frame gate warmed tx tx world item Cache (N.le_refl _) _
(eq_trans(proj2(path_mapped _ _ _ _ Mg Site))(eq_sym(proj2 Mg))) (reached_byte_order _ _ _ _ Site) _).
+ exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) delegation_guard_tail gate _ warmed (proj1 Mg) ltac:(vm_compute;reflexivity) Site)).
+ intros b len a R C;exact(Both b len a(or_intror R)C).
- destruct Cache as(_ & (_ & SlotW) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(t & _ & _ & _ & _ & E & End & _).
unfold gas_cell in SlotW;rewrite E in SlotW;injection SlotW as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame gate warmed world bs lo hi (table_address item) Forest E Room).
pose proof(proj1(Fit world 40(or_intror(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Both _ _ a Prefix).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz324c.

Module Qz324d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f0a Qz1f38 Qzdfe Qz8b7 Qz3 Qz17c Qz4e8 Qze11 Qze27 Qz450 Qzd62 Qze23 Qz44f Qz4a Qzde Qz23 Qz184 Qz18 Qzdf7 Qz2ac Qz5d5 Qze01 Qz621 Qze25 Qze1 Qze1e Qz81 Qz8b8 Qz11c8 Qz54 Qz323b Qz3249 Qz324a Qz324c Qzd66 Qze3 Qz5 Qzd0e Qzc08 Qz1e Qz889 Qz8f2 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_return_cache input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->
message_warm_handle en child msg ->system_recipient_inputs en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start world ->witness_storage_cache en tx world item ->cache_placed en world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning en bs tx msg fence first owns ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
message_tables_owning ended bs tx msg fence first owns /\witness_storage_cache ended tx world item /\cache_placed ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(dispatch_guard_cache input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)
as(gate & end_ & At & Ret & Exit & Hw & G & C & Pl).
change(message_tables_owning(state_frame ended)bs tx msg fence first base /\
witness_storage_cache(state_frame ended)tx world item /\cache_placed(state_frame ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab & Ev & _).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Visit At))as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(finished_delegated_buffer gate end_ false rv bs tx msg fence first base Mg G Ret)
as[(_ & Next & End)|(arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Next & End)].
- exact(after_delegation_cache start en gate end_ lower child bs tx msg fence first base rv world item
M (declaration_base _ _ _ D) U P Root Ev Cells Fr Field (reached_trans _ _ _ _ _ _ At Next) Reg G C Pl End Tm).
- destruct(warm_delegation_cache gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop
Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Cw & Pw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_code_cache input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gp & Cp & Pp).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
set(owns:=add_interval base key stop).
pose proof(delegated_result_tables en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post (or_introl Reg) Gp Done)as Gz.
pose proof Gp as(h & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a (memory post a) Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite frame_slot_offset in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite frame_slot_offset in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (delegated_result_tail,post)
(path_code _ _ (proj1 Me) _ _ Post) ltac:(vm_compute;reflexivity) _ z Done)as Ws.
destruct(cache_heap_words post z tx bs world item Cp Pp ltac:(lia) Dom Byte Ws Keep)as(Cz & Pz).
assert(E:state_frame arm=state_frame z)by now rewrite Frame,Eq,Back.
refine(after_delegation_cache start en arm end_ lower child bs tx msg fence first base rv world item
M (declaration_base _ _ _ D) U P Root Ev Cells Fr Field (reached_trans _ _ _ _ _ _ At Next) Reg _ _ _ End Tm).
+ change(message_tables_owning(state_frame arm)bs tx msg fence first base);rewrite E.
exact(narrow_message_tables z bs tx msg fence first owns base (fun b l O=>or_introl O) Gz).
+ change(witness_storage_cache(state_frame arm)tx world item);now rewrite E.
+ change(cache_placed(state_frame arm)world bs);now rewrite E.
Qed.
End Qz324d.

Module Qz324e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd65 Qz1f0a Qz1c13 Qz1f38 Qzdfe Qzd4 Qze11 Qze17 Qze50 Qze47 Qz184 Qz18 Qz1da Qz36d Qz8af Qzdbd Qz2ac Qz3d2 Qze01 Qz621 Qz81 Qz54 Qz55 Qz3242 Qz3240 Qzd66 Qz3b4 Qze3 Qz5 Qz159 Qzddd Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem opened_dispatch_owning_cache {F}(s t:state 64 F) child msg te bs pl rows n bo arr tx log builder fence first ws item kb:
mapped s ->opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->
empty_message s msg te ->system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
witness_storage_cache s tx ws item ->cache_placed s ws bs ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended finish rv,
reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised rv,ended) /\
(journal_child_exit raised s finish t (ValWord child) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\
state_frame finish=state_frame ended /\
witness_storage_cache dispatch tx ws item /\cache_placed dispatch ws bs /\
cache_prefix dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first /\
message_tables_owning dispatch bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first) /\
active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\
leaf_table_slot dispatch child 112 msg /\
exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\
memory_globals dispatch=memory_globals s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Place Prefix Run.
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)].
{ left;exact Skip. }
right.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:gas_cell depth child 112=panSem.Word msg)by(unfold gas_cell;now rewrite Mem).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(scalar_frame_access depth child 112 Md Record);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(reached_trans _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans (f_equal (@globals _ _) Frame) Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans (f_equal (@memory _ _) Frame) Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold heap_ptr_at;rewrite G;exact Ptr.
- intros;now rewrite Data. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia) Ws Cache Place ltac:(lia))as(Ready & Pl).
pose proof(prefix_table_heap_frame s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix Fr Ws)as Next.
pose proof(frame_message_tables s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(message_cache_ownership dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact Pl|split;[exact Next|split;[exact Own|split;[exact Act|]]]]].
split;[unfold system_recipient_inputs,gas_cell in *;now rewrite Data|split].
- unfold message_warm_handle,gas_cell in *;now rewrite G,Data.
- split;[now rewrite G|].
split.
+ change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+ exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold memory_globals;now rewrite Data,G.
Qed.
End Qz324e.

Module Qz324f.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import Qzd65 Qz1f0a Qz1c13 Qz1f38 Qzdfe Qz8b7 Qzd4 Qz3 Qz4e8 Qze11 Qz450 Qz44f Qz4a Qze50 Qz23 Qze47 Qz18 Qz1da Qzdf7 Qz8af Qze44 Qzdbd Qz2ac Qz5d5 Qz3d2 Qz81 Qz11c8 Qz54 Qz323b Qz3240 Qz324d Qz324e Qzd66 Qz3b4 Qze3 Qz5 Qzd0e Qzc08 Qz1e Qz8f2 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guestAst. Local Transparent guest_table.

Theorem prepared_system_cache input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s tx ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,journal_child_exit true s finish t (ValWord child)) \/
exists post,reached process_child_tail s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
message_tables_owning post bs tx msg fence first owns /\witness_storage_cache post tx ws item /\cache_placed post ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->
message_tables_owning finish bs tx msg fence first owns ->
witness_storage_cache finish tx ws item ->cache_placed finish ws bs ->
journal_child_exit false s finish t (ValWord child) ->
exists post,reached process_child_tail s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
message_tables_owning post bs tx msg fence first owns /\witness_storage_cache post tx ws item /\cache_placed post ws bs).
{ intros finish Domain Byte G C Pl (post & At & Eq & Ret).
exists post;split;[exact At|split;[exact Ret|]].
assert(Dom:memaddrs post=memaddrs finish)by(now rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms)).
assert(B:be post=be finish)by(now rewrite(reached_byte_order _ _ _ _ At),Byte).
split;[exact(owned_message_same_data finish post bs pl rows n bo arr tx log builder msg fence first owns
(fun _ _ O=>or_introl O) G Eq Dom B)|].
destruct G as(h & _ & _ & _ & _ & _ & _ & BT & _).
refine(cache_heap_words finish post tx bs ws item C Pl ltac:(lia) Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(opened_dispatch_owning_cache s t child msg te bs pl rows n bo arr tx log builder fence first ws item kb
Ms Layout Link Empty Input Warm Group Cache Place Prefix0 Run)as[Skip|(raised & dispatch & ended & finish & rv & Path & Eval & (Exit & Outcome) &
Data & Cached & Pl & _ & Own & Active & Args & Handle & Ev & Slot & depth & Prep & ToDepth & Prefix & At & DispatchData)].
- right;exact(Ready s eq_refl eq_refl (message_cache_ownership s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)
Cache Place Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Record);
[lia|reflexivity|lia|reflexivity]. }
assert(U:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Root Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Layout ToDepth Prefix At).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
destruct(dispatch_return_cache input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr tx log buf msg fence first ws item
D Sys Site Prior Saved Time Cells Record Slot Handle Args Bs Work Cached Pl Away Own Order Floor Ord Eval)as(G & C & Q).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
refine(Ready finish _ _ _ _ _ Exit).
+ change(memaddrs(state_frame finish)=memaddrs s);rewrite Data;change(memaddrs ended=memaddrs s).
now rewrite Dom,(proj2 Md),(proj2 Ms).
+ change(be(state_frame finish)=be s);rewrite Data;change(be ended=be s).
now rewrite Byte,(reached_byte_order _ _ _ _ Path).
+ change(message_tables_owning(state_frame finish)bs tx msg fence first owns);now rewrite Data.
+ change(witness_storage_cache(state_frame finish)tx ws item);now rewrite Data.
+ change(cache_placed(state_frame finish)ws bs);now rewrite Data.
Qed.
End Qz324f.

Module Qz3250.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import Qzd65 Qz1f0a Qz1c13 Qz1f38 Qz2e9 Qzdfe Qz8b7 Qzd7f Qzd4 Qz3 Qze11 Qz44f Qz4a Qze50 Qze47 Qze0 Qz1da Qz771 Qzdf7 Qzddc Qz301 Qz8af Qzdbd Qz5d5 Qz36e Qze1 Qz81 Qz11c8 Qz54 Qz323b Qz324f Qzd66 Qz321 Qz3b4 Qz328 Qze3 Qz5 Qzc08 Qze5b Qz1e Qz8f2 Qz159 Qz1c7 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem launch_system_cache input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s tx ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,journal_child_exit true s finish t (ValWord child)) \/
exists u fin,reached process_child_tail s process_launch_tail u /\
evaluate(process_launch_tail,u)=(Some(panSem.Return(ValWord child)),fin) /\state_frame t=state_frame fin /\
message_tables_owning u bs tx msg fence first owns /\witness_storage_cache u tx ws item /\cache_placed u ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
destruct(prepared_system_cache input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb
D Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Bs Work Cache Place Away Prefix0 Run)
as[Fail|(post & Ready & Done & Tables & Cached & Pl)].
- now left.
- right.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u & fin & Path & Launch & _ & End).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ End)as(z & Back & Final);rewrite Done in Back;injection Back as <-.
exists u,fin;split;[exact Launch|split;[exact End|split;[exact Final|]]].
assert(U:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Visit Ready))as Site.
pose proof(evaluate_clock _ _ _ _ Done)as Credit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_preparation_origin start post C Site)
as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached Qz1e.entry_call start preparation en)
by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D U P At ltac:(lia))
as(rec & Cur & Bottom & Room).
pose proof(normal_preparation_keys en post (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Data).
destruct(snapshot_effect post last rec (path_code _ _ C _ _ Site) Key Snap)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals post)by congruence.
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Words:forall a,w2n a+8<=w2n hp ->memory u a=memory post a).
{ intros a Bound;rewrite <-Mt;apply Keep;intro Eq;subst a.
rewrite frame_slot_offset in Bound by lia;change(w2n heap_limit)with scratchStart in Hi;lia. }
pose proof(path_visits _ _ _ _ _ Path _ _ (reached_root prepared post))as PathU.
pose proof(reached_domain _ _ _ _ PathU)as Dom.
pose proof(Qze50.reached_byte_order _ _ _ _ PathU)as Byte.
split.
+ refine(owned_message_tables_frame post u bs tx msg fence first owns hp hp Tables Hp _ Al (conj(N.le_refl _)Hi) _ _ Dom Byte Words).
* unfold heap_ptr_at;now rewrite Gl.
* now rewrite Gl.
* now rewrite Gl.
+ refine(cache_heap_words post u tx bs ws item Cached Pl ltac:(lia) Dom Byte _ _).
* now rewrite Gl.
* intros;apply Words;lia.
Qed.
End Qz3250.

Module Qz3251.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd65 Qz1c09 Qz8b7 Qzd4 Qz1edc Qz184 Qz1321 Qz15c7 Qz5 Qz670 Qzc08 Qz10e4 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* The message's access tables are above the fence, even when some
   arrays in the witness cache are newer than the block record. *)
Lemma cache_separated_message {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ak ws item:
active_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions ws item)s ->
leaf_table_slot s msg 152 first ->leaf_table_slot s msg 160 ak ->w2n first+88<=w2n ak ->
sourceBase<=w2n ws ->witness_storage_cache s tx ws item ->
exists hp old fresh warm,
runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm /\
(forall r,List.In r((old++fresh)++warm) ->apart_from(cache_regions ws item)r).
Proof.
intros Active (_ & _ & Away) (_ & A) (_ & K) Gap Base Cache.
destruct Active as(hp & old & fresh & warm & H & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj W(conj _ (conj ND Bounds))))))))))))))).
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(R & Clear).
exact(conj(fresh_instance_is_reusable s hp r R)Clear).
- intros r I;apply in_app_or in I as[Old|New].
+ refine(Away hp old fresh H Bl Tr _ r Old).
split.
* intros x X;destruct(proj1 Group x (in_or_app _ _ _ (or_introl X)))as(R & Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
* intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
+ assert(Higher:w2n first<=w2n(table_address r)).
{ unfold message_access_rows in W.
inversion W as[|a u aa us U Tail];subst.
inversion Tail as[|b v bb vs V Rest];subst.
inversion Rest;subst.
pose proof(proj2(proj1 U))as E;pose proof(proj2(proj1 V))as E'.
change(gas_cell s msg 152=panSem.Word(table_address u))in E.
change(gas_cell s msg 160=panSem.Word(table_address v))in E'.
rewrite A in E;rewrite K in E';injection E as Eq;injection E' as Eq'.
destruct New as[<-|[<-|[]]];[rewrite <-Eq;lia|rewrite <-Eq';lia]. }
intros b k c len J Seg.
pose proof(cache_regions_fit s tx ws item Base Cache b k J)as(_ & _ & Bound).
pose proof(proj1(proj1 Group r(in_or_app _ _ _ (or_intror New))))as R.
pose proof(reusable_segment_above_address s hp r c len(fresh_instance_is_reusable s hp r R)Seg).
unfold segment_apart;lia.
Qed.
End Qz3251.

Module Qz3252.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz1c09 Qz1f38 Qz8b7 Qz3 Qz1393 Qz450 Qz19bb Qz23 Qzd52 Qz18 Qz15c7 Qz5d5 Qz8c7 Qz81 Qz11c8 Qz321f Qz3220 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qzc0d.
Import Qz159 Qzce0.
Import Qz11ce Qze1 Qz54 Qz17c Qz44f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* In the history call the cache can already have grown.  Keep the live
   arrays in the mark layout even when they precede the new tx record. *)
Theorem system_cache_allocate input ctxt s0 k sys m lower bs bo arr pl rows n cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
lower<=clock sys ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
entry_cache start sys bs arr ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,m) ->
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache m tx world item /\cache_placed m world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)m.

Proof.
intros D start U P At Time Cat Cache Fresh.
pose proof Cat as((B & _ & _ & Low & End & _) & _ &
(hp & log & buf & items & r & H & J & Kb & Al & AB & Space & Bind & Group & Unique & Bounds & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
assert(Site:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(fresh_entry_tables start sys m lower bs pl rows n bo arr log (BuilderKeyBuffer buf) M Base Site U P Time Fresh
ltac:(lia) B (ex_intro _ hp(ex_intro _ items(conj H(conj Bind(conj Group(conj Unique Bounds)))))))as(tx & Active).
exists tx,log,buf;split.
{ pose proof Active as(stop & old & new & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(fresh_call_block_frame start sys m lower M Base Site U P Time Fresh)as(v & Hv & Tv & _).
unfold heap_ptr_at in H,Hv;rewrite H in Hv;injection Hv as <-;rewrite Ts in Tv;injection Tv as <-.
destruct Cat as(_ & _ & _ & hh & dir & parts & records & zones & kb & floor & _ & _ & _ & _ & _ & Span & _);lia. }
split;[exact J|split;[exact Kb|]].
destruct(prior_cache_allocate start sys m lower bs pl rows n bo arr tx log buf M Base U P Site Time Fresh
(system_entry_prior input ctxt s0 k sys lower bs bo arr pl rows n cell log D U P At Time Cat J Cache) Active)as(world & item & Work & Ready & Place & Gap & Layout).
exists world,item;refine(conj Work(conj _ (conj Ready(conj Place(conj _ Layout))))).
2:{ intros b len Seg;destruct(Gap b len Seg)as(K & J0 & A & _);exact(conj K(conj J0 A)). }
destruct(fresh_tx_site_heap start sys Qz8c7.fresh_tx_call M Base eq_refl Site)
as(h & Ptr & Low0 & High0 & Align).
destruct(fresh_call_block_frame start sys m lower M Base Site U P Time Fresh)as(v & Hv & Tv & _ & Dom & Byte & Words).
pose proof Active as(stop & old & new & _ & _ & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Hv;rewrite Ptr in Hv;injection Hv as <-;rewrite Ts in Tv;injection Tv as <-.
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)).
exists tx;refine(conj Ptr(conj Align(conj High0(conj Min _)))).
refine(witness_cache_word_frame m sys tx tx world item Ready (N.le_refl _) (eq_sym Dom)(eq_sym Byte) _ _).
- symmetry;exact(run_keeps_key _ _ (proj1 fresh_world_check)(Qz8c7.fresh_tx_call,sys)
(path_code _ _ (proj1 M) _ _ Site)(proj2 fresh_world_check) _ m Fresh).
- intros a L U0;symmetry;apply Words;unfold sourceBase in Min;lia.
Qed.
End Qz3252.

Module Qz3253.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz1f38 Qz3 Qz1 Qz1393 Qz450 Qz19b7 Qz23 Qzd52 Qzce6 Qz18 Qz15c7 Qz2ac Qz5d5 Qz8c7 Qz81 Qz8cc Qz11c8 Qz3220 Qz3247 Qz3252 Qz679 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz8c4 Qz8db Qz8be Qzc0d.
Import Qz1c09.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem system_cache_ext input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
lower<=clock ef ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->
Qz81.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](function_body guestFn_ext_code_of)ls rt ->
evaluate(function_body guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(panSem.Return ev),ef) ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid ->
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache (set_var(strlit "code")ev(set_locals(locals mid)ef)) tx world item /\cache_placed (set_var(strlit "code")ev(set_locals(locals mid)ef)) world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)(set_var(strlit "code")ev(set_locals(locals mid)ef)).

Proof.
intros D start At U P Cut Time Cat Cache Lo Fresh Ent Call Rmid.
pose proof(proj1(proj1 Cat))as Bs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(declaration_base _ _ _ D)as Bs0.
pose proof(mapped_preserved _ _ _ _ Fresh Ms)as Mm.
destruct(ext_entry_target mid ls rt(proj1 Mm)Ent)as(target & Key & KeyEx).
assert(KeyS:has_word sys(strlit "target")target).
{ destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names).
unfold has_word in Key|-*;rewrite Names in Key;exact Key. }
destruct(system_target_origin start sys target (proj1 M) At KeyS)as(g & Member & Actual).
destruct(system_static_target start sys g M Bs0 At Member)as(ptr & G & TLo & _);rewrite Actual in G;injection G as <-.
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At KeyS)as(owner0 & B & THi);rewrite Bs in B;injection B as <-.
assert(SiteEx:reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)(set_locals ls(dec_clock mid))).
{ eapply reached_child;[exact Rmid|change system_after_new with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail);exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]. }
destruct(system_cache_allocate input ctxt s0 k sys mid lower bs bo arr pl rows n cell
D U P At Cut Cat Cache Fresh)as(tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Ready & Place & Gap & Layout).
pose proof(system_address_cache input ctxt s0 k sys (set_locals ls(dec_clock mid)) ef lower bs pl rows n bo arr tx log buf world item target ev
D At SiteEx U P Time Bs Lo EndTx Work Ready Place (fun b len I=>proj1(Gap b len I)) Layout KeyEx
ltac:(unfold sourceBase in TLo;lia) ltac:(lia) Call)as(L & C & Q).
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;exact(conj Work(conj OriginCache(conj C(conj Q(conj Gap L))))).
Qed.
End Qz3253.

Module Qz3254.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz1c6 Qz1f38 Qz3 Qz1393 Qzd52 Qz15c7 Qz5d5 Qze1 Qz8c7 Qz81 Qz8b8 Qz8cc Qz11c8 Qz54 Qz3220 Qz3253 Qz906 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz8c4 Qz173 Qzc0d.
Import Qz1c09.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem system_cache_ready input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists ready last,reached(function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\lower<=clock last /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache ready tx world item /\cache_placed ready world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)ready.

Proof.
intros D start At U P Cut Run Cat Cache Lo.
pose proof(evaluate_clock _ _ _ _ Run)as Time.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ At)as C.
pose proof Run as SeqRun.
change(evaluate(Seq Qz8c7.fresh_tx_call system_after_new,sys)=(Some(panSem.Return ret),fin))in SeqRun.
destruct(returning_sequence Qz8c7.fresh_tx_call _ _ _ _ eq_refl SeqRun)as(mid & Fresh & Tail).
assert(Mid:reached (function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail,mid)=(Some(panSem.Return ret),fin))in Tail.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs & pc & ls & rt & ev & ef & last & Args & Look & SiteEx & Call & Post & Running & Exit).
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Mid) Fn Look)as ->.
assert(Tick:clock mid<>0).
{ intro Z;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite Args,Look,Z in Tail;discriminate Tail. }
pose proof(reached_return_time _ _ _ _ SiteEx)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(reached_return_time _ _ _ _ Post)as E;rewrite Run,Running in E;cbn[snd]in E.
exists (set_var(strlit "code")ev(set_locals(locals mid)ef)),last;split;[exact Post|split;[exact Running|split;[exact Exit|split;[lia|]]]].
exact(system_cache_ext input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef
D At U P ltac:(lia) ltac:(lia) Cat Cache Lo Fresh (ex_intro _ vs(conj Args(conj Look Tick))) Call Mid).
Qed.
End Qz3254.

Module Qz3255.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd65 Qz1c13 Qz20d6 Qz1f38 Qz8b7 Qzd4 Qz3 Qz17c Qz1edc Qzde9 Qz1 Qz1393 Qz4ff Qz450 Qz318 Qz44f Qze50 Qz23 Qzd52 Qz11ce Qz18 Qz3b7 Qz15c8 Qz2ac Qz5d5 Qz81 Qz8cc Qz11c8 Qz54 Qz22f1 Qz3251 Qz3220 Qz3254 Qzde8 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz889 Qz8f2 Qzdeb Qzdec Qz159 Qzddd Qz10e4 Qzd61 Qzc0d.
Import Qz1c09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init system_ext_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_cache_wrapper input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper end_ msg fence first,
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),end_) /\state_frame fin=state_frame end_ /\
lower<=clock end_ /\has_word wrapper(strlit "m")msg /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache wrapper tx world item /\cache_placed wrapper world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
cache_prefix wrapper world item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(system_cache_ready input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(ready & last & Ready & Ext & Exit & Time & tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Place & Gap & Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready last ret returning_system_constructor_path Ext)
as(wrapper & end_ & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof(proj1 Layout)as Gr.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & BT & TF & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.

pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- exact(reached_byte_order _ _ _ _ From).
}

pose proof(frame_block_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp next Gr Fr)as G.
destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
pose proof(ordinary_mark_layout_older ready wrapper bs pl rows n bo arr tx log buf _ hp next Layout G Ptr Hn ltac:(lia) Dom Byte (fun a _ H=>Keep a H))as New.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Mr) constructor_keeps_cache_pointer From))as WsKeep.
assert(Cw:witness_storage_cache wrapper tx world item).
{ refine(witness_cache_word_frame ready wrapper tx tx world item Cached (N.le_refl _) Dom Byte WsKeep _).
intros;apply Keep;lia. }
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
pose proof Cached as(_ & (_ & Slot) & _ & Room & R).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Pl:cache_placed wrapper world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame ready wrapper world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)).
pose proof(cache_regions_fit ready tx world item Base Cached)as Fit.
exists wrapper,end_,msg,hp,first;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cw|split;[exact Pl|split;[exact Gap|split;[exact Active|]]]]].
split.
- intros b len Seg;split;[exact(proj1(Gap b len Seg))|].
pose proof(proj2(proj2(Fit b len(or_intror Seg))));unfold segment_apart;lia.
- intros kb Small;split.
+ exists next;refine(conj Hn(conj Aln(conj _ (conj Base _))));[lia|].
exact(cache_regions_frame wrapper wrapper tx next world item Cw ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
+ split.
* intros b len Jb;unfold segment_apart;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(proj1(Gap b len Seg));lia.
* split.
-- intros b len Jb;unfold segment_apart;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(reusable_segment_above_address ready tx item b len(fresh_instance_is_reusable _ _ _ R)Seg);lia.
-- exact(cache_separated_message wrapper bs pl rows n bo arr tx log buf msg hp first ak world item Active New P1 P2 GapF Base Cw).
Qed.
End Qz3255.

Module Qz3256.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd64 Qzd65 Qzdfb Qz1c6 Qz1f0c Qz1c13 Qz1f38 Qzdfe Qz8b7 Qz3 Qz17c Qz1 Qz1393 Qz150 Qz5c0 Qz450 Qz318 Qz23 Qz31b Qzd52 Qz18 Qz3b5 Qz1da Qzdbd Qz382 Qz2ac Qz5d5 Qzef Qz81 Qzdbf Qzd75 Qz11c8 Qz54 Qz3242 Qz22f1 Qz3220 Qz3255 Qz906 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz889 Qz8f2 Qzdfc Qz5ff Qz159 Qzddd Qzc0d.
Import Qz1c09.
Import Qzd4 Qz4a Qz776 Qz8ae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example wrapper_ws_check:keeps_key(strlit "ws")outside_state_init message_wrapper=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_cache_process input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en mid frame msg te fence first,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\has_word en(strlit "msg")msg /\empty_message en msg te /\
gas_cell en msg 40=panSem.Word(n2w 30000000) /\system_recipient_inputs en msg bs /\
(exists before returned out entry,
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache en tx world item /\cache_placed en world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
cache_prefix en world item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(system_cache_wrapper input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(wrapper & last & msg & fence & first & Site & Wrap & Exit & Time & Msg & tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Pl & Gap0 & Warm & Gaps & PrefixCache).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(message_block_projection wrapper bs pl rows n bo arr tx log builder msg fence first Warm)as G.
pose proof(path_clock_bound _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:gas_cell wrapper msg 40=panSem.Word(n2w 30000000)).
{ refine(proj2(local_system_message_funded start wrapper msg (proj1 M) Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(paired_earlier_constructors start lower M (declaration_base _ _ _ D) U P _ x (or_introl eq_refl) Rx ltac:(lia)). }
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
assert(Ws:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws")).
{ exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Mw:code entry=guest_table) wrapper_ws_check E)). }
pose proof G0 as(hp & _ & _ & Ptr & _ & _ & BT & Th & _).
pose proof(table_heap_before _ _ _ _ Prefix)as H;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(placed_cache_frame entry en h stop tx bs world item Prefix ltac:(lia) Ws Cached Pl ltac:(lia))as(Cen & Pen).
assert(PaidEn:gas_cell en msg 40=panSem.Word(n2w 30000000)).
{ pose proof(message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)as Room.
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold gas_cell;rewrite Keep;[exact Paid|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,fence,first.
split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact PaidEn|split;[exact ArgsEn|]]]]]].
split.
- exists (set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,entry.
split;[exact I|split;[apply bind_same|split;[reflexivity|exact(conj In(conj E R))]]].
- exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cen|split;[exact Pen|split;[exact Gap0|split;[exact WarmE|split;[exact Gaps|]]]]]].
intros kb LowKb;exact(prefix_table_heap_frame entry en world item kb bs pl rows n bo arr tx log builder msg fence first h stop (cache_prefix_data world item kb bs pl rows n bo arr tx log builder msg fence first wrapper entry (fun _ _=>eq_refl) eq_refl eq_refl eq_refl (fun _ _=>eq_refl) (PrefixCache kb LowKb)) Prefix Ws).
Qed.
End Qz3256.

Module Qz3257.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd65 Qze16 Qz1c13 Qz1f38 Qzdfe Qz8b7 Qzd4 Qz3 Qz17c Qze11 Qz1 Qz1393 Qz318 Qzd52 Qz1da Qz8af Qzdbd Qz382 Qz5d5 Qze1 Qz81 Qz8b8 Qz11c8 Qz54 Qz3242 Qz22f1 Qz3220 Qz3256 Qz3b4 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz889 Qz8f2 Qz5ff Qz899 Qz159 Qzddd Qzc0d.
Import Qz1c09.
Import Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")outside_state_init process_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_cache_open input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en after last frame msg te fence first,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\
gas_cell after msg 40=panSem.Word(n2w 30000000) /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
(exists before returned out entry,
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache after tx world item /\cache_placed after world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
cache_prefix after world item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Sys)as Cs.
destruct(system_cache_process input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & mid & frame & msg & te & fence & first & Visit & Body & Name & Empty & Paid & Inputs & Cont &
tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Pl & Gap & Warm & Gaps & Prefix).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(message_block_projection en bs pl rows n bo arr tx log builder msg fence first Warm)as Active.
assert(U:unpaired_releases_from Qz1e.entry_call start (lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words Qz1e.entry_call start (lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(active_process_open input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder
D U P (reached_trans _ _ _ _ _ _ Sys Visit) Name Empty Active Body ltac:(lia))
as(after & last & At & Ret & Names & Layout & Packet & Link & EmptyAfter & G & h & Fr & Handle).
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ Cs _ _ Visit) open_process_keeps_cache_pointer At))as WsAfter.

pose proof Active as(h0 & old & fresh & Ptr & _ & _ & Before & After & _).
unfold heap_ptr_at in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as <-.
destruct(placed_cache_frame en after h h tx bs world item Fr ltac:(lia) WsAfter Cached Pl ltac:(lia))as(Ca & Pa).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Body,Ret in T;cbn[snd]in T.
exists en,after,last,frame,msg,te,fence,first;split;[exact Visit|split;[exact At|split;[exact Ret|split;[lia|]]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split.
{ pose proof(message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)as Room.
destruct Fr as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold gas_cell;rewrite Keep;[exact Paid|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]. }
split;[exact(Handle fence first Warm)|split].
- exact(system_recipient_inputs_frame en after msg bs h h Inputs Fr
(message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split;[exact Cont|].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Ca|split;[exact Pa|split;[exact Gap|]]]].
split;[exact(frame_message_tables en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)|].
split;[exact Gaps|intros kb Low].
exact(prefix_table_heap_frame en after world item kb bs pl rows n bo arr tx log builder msg fence first h h (Prefix kb Low) Fr WsAfter).
Qed.
End Qz3257.

Module Qz3258.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzd65 Qz1f0a Qz1f38 Qzdfe Qz8b7 Qzd4 Qz3 Qze11 Qz1 Qz1393 Qz44f Qzd52 Qze47 Qz1da Qz8af Qzdbd Qz382 Qz5d5 Qz81 Qz11c8 Qz54 Qz22f1 Qz3220 Qz3250 Qz3257 Qzd66 Qz321 Qz3b4 Qze3 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz5ff Qz899 Qzc0d.
Import Qz1c09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_cache_to_launch input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en after last frame msg te fence first,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\
message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
(exists before returned out entry,
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned)) /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache after tx world item /\cache_placed after world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord frame)),last) /\
exists finish,journal_child_exit true after finish last (ValWord frame)) \/
exists u fin,reached process_child_tail after process_launch_tail u /\
evaluate(process_launch_tail,u)=(Some(panSem.Return(ValWord frame)),fin) /\state_frame last=state_frame fin /\
message_tables_owning u bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) /\
witness_storage_cache u tx world item /\cache_placed u world bs).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
destruct(system_cache_open input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & after & last & frame & msg & te & fence & first & En & At & Ret & Time & Names & Layout & Packet &
Link & Empty & _ & Handle & Input & Caller & tx & log & buf & Bound & Log & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Group & Records & Prefix).
exists en,after,last,frame,msg,te,fence,first.
split;[exact En|split;[exact At|split;[exact Ret|split;[exact Time|split;[exact Names|]]]]].
split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Empty|split;[exact Handle|split;[exact Input|split;[exact Caller|]]]]]]].
exists tx,log,buf;split;[exact Bound|split;[exact Log|split;[exact Buf|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cached|split;[exact Pl|split;[exact Gaps|split;[exact Group|split;[exact Records|]]]]]].
pose proof(proj1 Work)as Start.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
(* This argument only witnesses separation of a low interval.
    The launch conclusion has no dependency on a key-buffer identity. *)
refine(launch_system_cache input ctxt s0 k sys after last lower frame bs pl rows n bo arr tx log buf msg te fence first world item (n2w 0)
D Sys (reached_trans _ _ _ _ _ _ En At) Prior Saved _ Time Layout Link Empty Input Handle Group
(conj Lo Bound) ltac:(lia) (proj1(proj1 Cat)) Work Cached Pl _ (Prefix _ _) Ret).
- rewrite Run;exact Cut.
- intros b len Seg;exact(proj1(Gaps b len Seg)).
- change(0+32<=w2n world);assert(32<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.
End Qz3258.

Module Qz3259.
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
Import Qzd65 Qz2b68 Qz1f0a Qz1f4f Qz8b7 Qz3 Qz1 Qz1393 Qz44f Qz3d1 Qz8b1 Qz26e9 Qz1da Qz2e5 Qz5d5 Qzd78 Qze25 Qze1 Qz26ea Qz81 Qz8b8 Qz3220 Qz323a Qz323f Qz3068 Qz3258 Qzd66 Qz321 Qz3b4 Qz60b Qze3 Qz5 Qz1700 Qz1e Qz8f2 Qz142d Qz13d3.
Import Qz2698 Qz54.
Import Qz1c09 Qzc0d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem system_driver_seed input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
(exists tailfin final rv,
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
evaluate(driver,head)=(Some(panSem.Return rv),final) /\state_frame tailfin=state_frame final) /\
(forall packet:word 64,w2n tx<=w2n packet ->packet_clear head packet) /\
(exists w q,live_cache sys w q /\witness_storage_cache head tx w q) /\
forall address,launch_rollback_seed head tx log address ->root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Sys)as C.
destruct(system_cache_to_launch input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)
as(en & other & last & frame & m & te & lower0 & top & En & Child & Ret & Time & (_ & M) & Layout & Packet &
Link & Empty & Handle & Input & Caller & tx0 & log0 & buf0 & Bound & J & Buf & world & item & Work & OriginCache &
Cached & Pl & Gaps & Tables & Records & Cases).
assert(other=after).
{ apply(unique_system_preparation sys other after C).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ En Child)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Tail(child_tail_preparation_site after)). }
subst other;unfold has_word in M,Msg;rewrite Msg in M;injection M as <-.
rewrite Log in J;injection J as <-.
destruct Cases as[(Fail & _)|(u & z & Launch & Body & Back & Own & W & P)].
{ destruct(driver_requires_prepared after head (path_code _ _ C _ _ Tail)(reached_trans _ _ _ _ _ _ At Head))as(post & Prepared).
destruct(reached_prepared_normal after post (path_code _ _ C _ _ Tail)Prepared)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(unique_system_launch sys u launch C (reached_trans _ _ _ _ _ _ Tail Launch) Site)as Same;subst u.
rewrite Call in Body;injection Body as Ec Ez;subst frame z.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof Own as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0 & _).
rewrite Ts in T0;injection T0 as <-.
assert(Cover:message_tables_owning launch bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)).
{ apply(message_reservation_join launch bs tx msg fence first lower0 top _ _ Group).
exact(narrow_message_tables launch bs tx msg lower0 top _ (cache_regions world item)(fun _ _ R=>or_intror R) Own). }
assert(U:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(S:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Tm:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(Base:sourceBase<=w2n world)
by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)).
destruct(quiet_launch_storage input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf msg fence first world item
D U S (reached_trans _ _ _ _ _ _ Sys Site) Tm Active Cover Quiet P W Call Base (conj Lo Bound) Records
(fun b len Seg=>proj1(proj2(Gaps b len Seg))))as(h & final & out & Visit & Drive & End & CHead & Storage).
pose proof(unique_system_driver sys h head C (reached_trans _ _ _ _ _ _ Site Visit)(reached_trans _ _ _ _ _ _ Site Head))as E.
subst h;split;[exists last,final,out;exact(conj Ret(conj Drive(eq_trans Back End)))|].
split;[intros packet Size;exact(packet_clear_initial head tx packet world item CHead Size)|split;[exists world,item;exact(conj OriginCache CHead)|exact Storage]].
Qed.

Theorem system_driver_storage input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
launch_rollback_seed head tx log address ->root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed Root Fields ev rec tail Chain.
exact(proj2(proj2(proj2(system_driver_seed input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head))) address Seed Root Fields ev rec tail Chain).
Qed.
End Qz3259.

Module Qz325a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qz19a2 Qz3b4 Qzddd Qze11 Qz8af Qze14 Qzdbd Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem initialized_system_open_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process after last frame msg te tx log buf address fence first,
reached body sys process_body process /\reached process_body process process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
opened_child_layout after frame /\gas_cell after frame 112=Word msg /\empty_message after msg te /\
active_message_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs after msg bs /\message_warm_handle after frame msg /\
empty_rollback_fields after tx log address /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(returning_system_catalog_at_reserved_process_with_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(process & mid & frame & msg & te & wrapper & returned & before & last0 & packet & tx & log & buf & directory & floor & fence & first
& (address & Fields) & _ & Wr & _ & ToProcess & Body & _ & _ & _ & _ & _ & Time & _ & Msg & Empty & Order & Front & _ & _ & _ & _ & Group & Active & Inputs & _).
pose proof(reached_trans _ _ _ _ _ _ Wr ToProcess)as From.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site From))as Root.
assert(U1:unpaired_releases_from Qz1e.entry_call start(lower+1))by(intros p x f args b ls sh Pairs At Call Ent Enough;exact(U p x f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:saved_pair_words Qz1e.entry_call start(lower+1))by(intros tag x sp fp A B;exact(P tag x sp fp A ltac:(lia))).
destruct(active_process_open_rollback_fields input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log (BuilderKeyBuffer buf) address
D U1 P1 Root Msg Empty Group Fields Body Time)
as(after & last & Visit & RunTail & _ & _ & _ & Layout & _ & Link & Env & _ & hp & Post & Fr & _ & Warm).
pose proof(frame_message_tables process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as ActiveAfter.
pose proof(message_before_frame process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as Fit.
exists process,after,last,frame,msg,te,tx,log,buf,address,fence,first.
exact(conj From(conj Visit(conj RunTail(conj Layout(conj Link(conj Env(conj ActiveAfter
(conj(system_recipient_inputs_frame process after msg bs hp hp Inputs Fr Fit)(conj(Warm fence first Active)(conj Post(conj Front Order))))))))))).
Qed.
End Qz325a.

Module Qz325b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz4e8 Qze17 Qze48 Qz1695 Qz16ab Qz18 Qz1da Qz36d Qz8af Qzdbd Qz2ac Qz10 Qz3d2 Qz621 Qz81 Qz55 Qze3 Qz5 Qzc.
Import Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma preparation_header_step {F}(s t:state 64 F) child msg te tx:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
evaluate(preparation,s)=(None,t) ->
(forall depth dispatch ended v,reached preparation s depth_prepare depth ->
memory_globals depth=memory_globals s ->reached depth_prepare depth dispatch_body dispatch ->
state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended tx) ->
txh_keep s t tx /\FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M (Rec & Ev & _) Link (Size & _ & Env & Zero) Run Keep.
destruct(source_work_total statement_steps preparation s)as(k & Work).
destruct(normal_preparation_mapped_trace s t k (proj1 M) Run Work)
as[(MG & _)|(depth & finish & rv & j & Code & InData & Body & _ & OutData & _ & _ & At)].
{ injection MG as Mem Gl;split;[exact(txh_mem s t tx Mem)|now rewrite Gl]. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
split.
- destruct(empty_depth_finished_dispatch false depth finish child msg te rv Code Ed Dom L E Z Body)
as(en & last & v & Site & Init & Call & End).
assert(Data:memory_globals en=memory_globals s)
by(unfold memory_globals;rewrite (f_equal (@memory _ _) Init:memory en=memory depth),
(f_equal (@globals _ _) Init:globals en=globals depth),Mem,Gl;reflexivity).
specialize(Keep depth en last v At ltac:(unfold memory_globals;now rewrite Mem,Gl) Site Init Call).
intros a A;rewrite Back,(f_equal (@memory _ _) End:memory finish=memory last),Keep.
+ now rewrite(f_equal fst Data:memory en=memory s).
+ unfold Qz1695.journal_header,gas_cell;now rewrite(f_equal fst Data:memory en=memory s).
- assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth child _ Md Rec);
[lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(empty_depth_keeps_journal depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.
End Qz325b.

Module Qz325c.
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
Import Qzd65 Qz1c6 Qz3 Qz4e8 Qz16b3 Qz1733 Qz2c2 Qz8b1 Qz23 Qz1735 Qz16ab Qze5c Qz3de Qz18 Qz1da Qz2ac Qz5d5 Qz3d2 Qzd78 Qze1 Qz81 Qz3242 Qz679 Qz321 Qz3b4 Qze3 Qz5 Qz1700 Qz1e Qz173 Qz1c7 Qz142d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_seed_from_open input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
reached process_child_tail after process_launch_tail s ->lower<=clock s ->active_child s child ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->quiet_system_message s child ->
reached process_launch_tail s driver head ->
active_message_tables after bs pl rows n bo arr tx log builder msg fence first ->
empty_rollback_fields after tx log address ->txh_keep after s tx ->launch_journal_fields s log ->
launch_rollback_seed head tx log address.
Proof.
intros D start U Saved Sys After At Time Ev Run Quiet Visit Tables Fields Keep Journal.
pose proof(reached_trans _ _ _ _ _ _ After At)as Path.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(seed_from_after after after s bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) address (fun _ _ H=>H)
Tables (message_block_projection _ _ _ _ _ _ _ _ _ _ _ _ _ Tables) Fields (txh_refl after tx) Keep
(reached_domain _ _ _ _ At) Journal)as Seed.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec & Fr & Cur & Floor & Gap).

destruct(launch_tail_start _ _ _ Run)as(next & Call & Tail).
assert(Step:reached process_launch_tail s driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Empty:empty_word s)by exact(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(launch_seed_head s next actual child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.

pose proof(unique_system_driver sys actual head (path_code _ _ (proj1 M) _ _ Sys)
(reached_trans _ _ _ _ _ _ Path Rhead)(reached_trans _ _ _ _ _ _ Path Visit))as Same.
now rewrite <-Same.
Qed.
End Qz325c.

Module Qz325d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import Qzd65 Qz2b68 Qz2e9 Qz1c3 Qzd4 Qz3 Qz16b3 Qze02 Qz4a Qz8b1 Qz23 Qz16ab Qz1697 Qz31b Qze0 Qz18 Qz26e9 Qz1da Qz8af Qzdbd Qz2ac Qz5d5 Qz621 Qz36e Qz2797 Qzd78 Qze1 Qz26ea Qz81 Qz55 Qz325b Qz325c Qz321 Qz3b4 Qz328 Qze3 Qz5 Qz1700 Qz670 Qze5b Qz1e.
Import Qz54 Qz36d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_seed_dispatch input ctxt s0 k lower out sys after last s t head child bs pl rows n bo arr tx log builder msg te fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start output_init out ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),last) ->
reached process_child_tail after process_launch_tail s ->lower<=clock s ->active_child s child ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->quiet_system_message s child ->
reached process_launch_tail s driver head ->
opened_child_layout after child ->gas_cell after child 112=Word msg ->empty_message after msg te ->
active_message_tables after bs pl rows n bo arr tx log builder msg fence first ->
empty_rollback_fields after tx log address ->
(forall depth dispatch ended v,reached preparation after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body dispatch ->
state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended tx) ->
launch_rollback_seed head tx log address.
Proof.
intros D start U Saved Out To After Done At Time Ev Run Quiet Visit Layout Link Empty Tables Fields Keep.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys After)as Root.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(driver_requires_prepared after head (proj1 Ma)(reached_trans _ _ _ _ _ _ At Visit))as(q & Hit).
destruct(reached_prepared_normal after q (proj1 Ma)Hit)as(post & Prep).
assert(Ready:reached process_child_tail after prepared post).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact Prep].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Ret:evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last)).
{ change(evaluate(Seq Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),last))in Done.
rewrite skip_before_eval,evaluate_eqn in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate,Prep in Done;exact Done. }
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Ret)as(u & fin & Path & Launch & _ & End).
pose proof(unique_system_launch sys u s (path_code _ _ (proj1 M) _ _ Sys)
(reached_trans _ _ _ _ _ _ After Launch)(reached_trans _ _ _ _ _ _ After At))as Same;subst u.
pose proof(reached_trans _ _ _ _ _ _ Root(child_tail_preparation_site after))as Here.
destruct(preparation_record_bounds input ctxt s0 k lower after D U Saved Here
(N.le_trans _ _ _ Time (path_clock_bound _ _ _ _ At)))as(rec & Cur & Bottom & Room).
pose proof(normal_preparation_keys after post (proj1 Ma) Prep (strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Snap & Data).
destruct(snapshot_effect post z rec (path_code _ _ (proj1 Ma) _ _ Ready) Key Snap)as(G & Words).
injection Data as Mt Gt.
destruct(preparation_header_step after post child msg te tx Ma Layout Link Empty Prep Keep)as(K & J).
refine(system_seed_from_open input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address
D U Saved Sys After At Time Ev Run Quiet Visit Tables Fields _ _).
- intros a H;rewrite <-Mt,Words;[exact(K a H)|].
assert(L:w2n a+8<=scratchStart).
{ destruct H as[Cell|Header].
- destruct Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
unfold contained_word in Cell;change(w2n hp<=scratchStart)in Hi;lia.
- exact(proj1(header_msg_layout after bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) a (fun _ _ O=>O) Tables Header)). }
intro Eq;subst a;rewrite frame_slot_offset in L by lia;lia.
- pose proof(reached_trans _ _ _ _ _ _ To After)as A.
destruct(fixed_journal_pair start out s after _ _ (proj1 M) Out(reached_trans _ _ _ _ _ _ A At) A)as(EJ & EC).
destruct Fields as(_ & _ & Zero & Name & Cap & _).
unfold launch_journal_fields;rewrite EJ,EC;split;[rewrite <-Gt,G,J;exact Zero|exact(conj Name Cap)].
Qed.
End Qz325d.

Module Qz325e.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import Qzd65 Qz2b68 Qz1c3 Qzdfe Qz8b7 Qzd4 Qz3 Qz17c Qze11 Qz1393 Qz156d Qz19a6 Qz44f Qz8b1 Qz16ab Qz325a Qz26e9 Qz1da Qzdf7 Qz8af Qzdbd Qz5d5 Qz621 Qz2797 Qzd78 Qze1 Qz26ea Qz81 Qz8b8 Qz55 Qz325d Qz321 Qz3b4 Qze3 Qz5 Qz1700 Qz1e Qz13d3.
Import Qz54 Qz36d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Local Example child_tail_ts:keeps_key (strlit "ts") no_fresh_tx process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_seed_at_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
reached process_launch_tail launch driver head ->
(forall msg te buf fence first,opened_child_layout after child ->gas_cell after child 112=Word msg ->
empty_message after msg te ->active_message_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first ->
system_recipient_inputs after msg bs ->message_warm_handle after child msg ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
forall depth dispatch ended v,reached preparation after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body dispatch ->
state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended tx) ->
exists address,launch_rollback_seed head tx log address.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Keep.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ M _ _ Sys)as C.
pose proof(path_code _ _ C _ _ Tail)as A.
destruct(initialized_system_open_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)
as(process & other & last & frame & msg & te & tx0 & log0 & buf & address & fence & first & En & Child & Ret &
Layout & Link & Empty & Tables & Inputs & Handle & Fields & Floor & Order).
assert(other=after).
{ apply(unique_system_preparation sys other after C).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ En Child)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Tail(child_tail_preparation_site after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec & Cur & Gap).
destruct(child_tail_launch after last _ rec A Cur Ret)as[(r & failed & Fail)|(post & u & z & Prep & Launch & Body & _)].
{ destruct(driver_requires_prepared after head A (reached_trans _ _ _ _ _ _ At Head))as(q & Hit).
destruct(reached_prepared_normal after q A Hit)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(unique_system_launch sys u launch C (reached_trans _ _ _ _ _ _ Tail Launch) Site)as Same;subst u.
rewrite Call in Body;injection Body as Eq _;subst frame.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "ts") ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_ & _ & _ & J0 & _).
rewrite(proj1(fixed_journal_pair start out after sys _ _ M Out(reached_trans _ _ _ _ _ _ To Tail) To)),J in J0.
injection J0 as <-.
assert(Time:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exists address.
exact(system_seed_dispatch input ctxt s0 k lower out sys after last launch launched head child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg te fence first address D U1 P1 Out To Tail Ret At Time Active Call Quiet Head Layout Link
Empty Tables Fields (Keep msg te buf fence first Layout Link Empty Tables Inputs Handle Floor Order)).
Qed.
End Qz325e.

Module Qz325f.
Import Qz129f.
Import Qz31f8.
Import Qz30c9.
Import Qz322d.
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
Import Qzd65 Qz1c09 Qz1f4f Qz1c3 Qz8b7 Qz3 Qz1 Qz1393 Qz1898 Qz1b4 Qz8b1 Qzd52 Qzf46 Qzf Qz1da Qz2e5 Qz5d5 Qzd78 Qz81 Qz8b8 Qz54 Qz2fba Qz22f1 Qz3220 Qz3237 Qz3239 Qz234d Qz303c Qz306b Qz3259 Qz325e Qz321 Qz3b4 Qz60b Qze3 Qz5 Qz1700 Qz1e Qz8f2 Qz22e7.
Import Qz182f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_storage_initial input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
has_word after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
active_message_tables launch bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
reached process_launch_tail launch driver head ->
w2n cell+8<=w2n bs ->
root_structure head ->root_operand_placement head ->beacon_packet_fields head ->
w2n log+Qzd52.journal_bytes<=w2n tx /\
(lower<=clock head ->protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames head)).
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Seed:exists address,launch_rollback_seed head tx log address).
{ refine(system_seed_at_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log
D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
intros depth dispatch ended v.
exact(history_header_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v
D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address & Seed).
split;[exact(proj1(proj2(proj2 Seed)))|intro Time].
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Tail (reached_trans _ _ _ _ _ _ At Head)))as Visit.
assert(U1:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exact(placed_storage_initial input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first
D Visit U1 P1 ltac:(lia) Root Place Fields
(system_driver_storage input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed)).
Qed.
End Qz325f.

Module Qz3260.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import ListNotations.
Import Qz2f01 Qz1c09 Qz208f Qz267a Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qzf46 Qzf Qz1da Qz10 Qz15af Qz81 Qz54 Qz304b Qz31d8 Qz234d Qz3193 Qz306b Qz306c Qz311f Qz5 Qzc08 Qz1e Qzc Qz159.
Import Qz30b8 Qz30b7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Joint.
Context (start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Theorem history_writer_motion (Live:S->Prop):
motion_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
history_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros Main x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(Main x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(Clean & Op).
split.
- intro C;destruct(Clean C)as(Store & Motion).
split;[exact Store|]. intros _ hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
- intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
destruct(Op pc u op NC Pc Site Fetch Call EndFrame No Here Writer)as(Store & Motion).
split;[exact Store|]. intro More.
intros hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
Qed.
End Joint.
End Qz3260.

Module Qz3261.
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
Import Qz1c09 Qz20d6 Qz6aa Qz6a8 Qzd4 Qz3 Qz17c Qz1 Qz1767 Qz318 Qz44f Qz4a Qz197 Qz279c Qz2b40 Qz7 Qz1321 Qz18 Qzc0c Qz5d5 Qze1 Qz81 Qz8b8 Qz54 Qz3220 Qz1395 Qze3 Qze99 Qzf0d Qz670 Qz1396 Qzc08 Qz1e Qz889 Qz2a7c Qz5fe Qz5ff Qz159 Qzc06 Qzd60 Qz10e4 Qzc0d.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Lemma mark_world_keep:keeps_key(strlit "ws")outside_state_init system_mark_dec=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst.

Lemma packet_preserves_property {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first (owns:word 64->N->Prop) property:
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
w2n msg+176<=w2n packet ->owns packet bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,heap_ptr_at s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
represented_rows s bs property ->represented_rows t bs property.
Proof.
intros Runtime (hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & _) After Own Dom Byte WriteAll R0.
pose proof Runtime as(h & os & fs & ws & Ptr & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tr & Warm & Gr & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws) a ->memory t a=memory s a).
{ intros a [BB|[TT|[Msg| (r & b & size & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b size Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold segment_apart in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
intros top other Bt Rt.
pose proof(bound_instance_list_unique t top hp bs _ other old Bt BlT Rt ReadyT)as ->.
exact(R0 hp old B (fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
Qed.

Theorem mark_entry_cache (start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
entry_cache start s bs arr ->
(forall hp world item,heap_ptr_at s hp ->witness_storage_cache s hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w) ->
entry_cache start t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own (h & world & item & Ptr & Work & Cache & Place & Gap) Apart.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite frame_slot_offset in Small by(pose proof(w2n_lt hp);lia);lia]. }
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t hp top world item Cache (proj1 Span) _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(system_mark_dec,s)
(path_code _ _ (proj1 M) _ _ Site)mark_world_keep _ t Done).
+ intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold contained_word in Cell;lia|].
apply Write;[unfold contained_word in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- intros b len Seg;destruct(Gap b len Seg)as[EarlySeg|[Late Sep]];[now left|right;split;[exact Late|]].
refine(packet_preserves_property s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Tables Catalog Msg Own Dom Byte _ Sep).
intros h Ptr a Small Away.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
apply Write;[exact Small|intros ->;rewrite frame_slot_offset in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition incorporated_cache (start sys:state 64 HostMemory.HostMemory) bs arr :=
exists before mark packet,reached body sys system_incorporate_then_mark before /\
has_word before(strlit "out")packet /\evaluate(system_incorporate_call,before)=(None,mark) /\
entry_cache start mark bs arr /\
forall hp world item,heap_ptr_at mark hp ->witness_storage_cache mark hp world item ->
forall b len,instance_segments item b len ->~contained_word b len (packet+n2w 40)%w.

Theorem joined_entry_cache (start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->joined_incorporation sys fin rv bs pl rows n bo arr cell ->
incorporated_cache start sys bs arr ->entry_cache start fin bs arr.
Proof.
intros M Base U P Root Run Cut Sponge Merge (u & v & out & Ru & Out & Ev & Cache & Apart).
destruct Merge as(before & mark & last & packet & tx & log & buf & directory & floor & msg & fence & tab & stop &
At & Packet & Inc & Mark & RetFrame & Geo & J & Early & Room & Ext & Rows & Output & Keep & Gr & Safe).
assert(u=before)by exact(incorporate_site_unique sys u before(path_code _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as <-.
unfold has_word in Out;rewrite Packet in Out;injection Out as <-.
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:has_word mark(strlit "out")packet)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Inc);exact Packet).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
change(entry_cache start(state_frame fin)bs arr);rewrite RetFrame.
exact(mark_entry_cache start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P (reached_trans _ _ _ _ _ _ Root Visit) OutM Mark ltac:(lia) Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl)) Cache Apart).
Qed.
End Qz3261.

Module Qz3262.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Import Qz1c09 Qz3221 Qz306c Qz2c3c Qz22f1 Qz3220 Qz3261 Qz17c Qz26dd Qz889 Qz5fe Qz5ff Qz1 Qz3 Qz81 Qz2b40 Qz273f Qz10d0 Qz628 Qze1 Qzd4 Qz20d6 Qzc06 Qze3.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


(* The scan frame only uses its last address as a numeric lower bound
   plus 176. For history, inherited arrays can precede the real message.
   Use the end of the output area for that lower bound. *)
Definition history_cut (arr:word 64):word 64:=n2w(w2n arr-48).

Lemma history_cut_end (arr:word 64):
48<=w2n arr ->w2n(history_cut arr)+176=w2n arr+128.
Proof.
intros A;unfold history_cut;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt arr);lia);lia.
Qed.

Lemma history_scan_data (s:state 64 HostMemory.HostMemory) ws item bs arr tx packet:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
live_cache s ws item ->cache_placed s ws bs ->history_bands bs arr tx packet item ->
scan_cache_data s ws bs (n2w 88) (history_cut arr) (scan_high_arrays (history_cut arr) item) item /\
(forall b len,scan_high_arrays (history_cut arr) item b len ->segment_apart b len packet 96).
Proof.
intros L A B C (h & Ptr & _ & _ & Base & W & Slot & Size & Older & Ready) Place Bands.
pose proof(history_cut_end arr ltac:(lia))as Cut.
unfold sourceBase in Base.
split.
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ h Ready)(conj _ _))))))).
+ change(w2n(n2w 88:word 64))with 88;lia.
+ intros c k Seg.
pose proof(inner_segment_span s h item c k (fresh_instance_is_reusable s h item Ready) Seg)as Span.
specialize(Bands c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+ exact(fun _ _ J=>J).
- intros c k (Seg & High);specialize(Bands c k Seg);unfold segment_apart;lia.
Qed.

Lemma history_builder_data {F}(s t:state 64 F)ws bs pl msg X item:
live_cache s ws item ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept X s t ->(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros (hp & _ & _ & _ & _ & _ & _ & _ & _ & Ready) Dom Byte Keep Early (PW & Placed & (D & Slot) & Size & Older & (h & L & W & Wide & Live) & Loc & High).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & bound & kinds & live & child & At & End & _).
unfold gas_cell in Slot;rewrite Slot in At;injection At as <-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold gas_cell;rewrite Early;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _ (conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(table_contents_frame s t h h _ _ _ (table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C.
pose proof(inner_segment_span s hp item b len (fresh_instance_is_reusable s hp item Ready) J)as Span.
destruct(Loc b len J)as[(P & E)|A].
+ unfold contained_word in C;apply Early;lia.
+ exact(Keep b len a(High b len(conj J A))C).
Qed.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* Storage lookup may grow the cache during the builder. The merge
   frame is for the returned instance and its current arrays. *)
Theorem history_incorporated_cache (start sys before mark:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log builder msg fence first packet:
code sys=guest_table ->entry_cache start sys bs arr ->
reached body sys system_incorporate_then_mark before ->
has_word before(strlit "out")packet ->evaluate(system_incorporate_call,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
w2n packet+96<=dimword 64 ->
receipt_cache_owner before bs pl rows n bo arr tx log builder msg fence first ->
(forall w q,live_cache before w q ->history_bands bs arr tx packet q) ->
(forall ws item,live_cache before ws item ->cache_placed before ws bs ->
history_bands bs arr tx packet item ->witness_cache_after_workspaces start ws ->
forall build mid,reached system_incorporate_call before builder_incorporation_call build ->
state_frame build=state_frame before ->evaluate(builder_incorporation_call,build)=(None,mid) ->
exists next,scan_cache_data mid ws bs (n2w 88) (history_cut arr)
(fun p k=>segment_apart p k packet 96) next /\
forall en z ret,reached system_incorporate_call before (function_body guestFn_merge_tx_into_block) en ->
state_frame en=state_frame mid ->
evaluate(function_body guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
state_frame mark=state_frame z ->clock mark=clock z ->
exists w hp old others region,
region (n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,scan_high_arrays (history_cut arr) next c k ->region c k) /\
owns_kept region en z /\state_frame w=state_frame z /\top_state w hp region bs tx arr old others) ->
incorporated_cache start sys bs arr.
Proof.
intros M (_ & world & q & _ & Work & (Name & _) & _) At Out Inc L A B C End
(ws & item & _ & Place & Cache & _) Layout Merge.
pose proof Cache as(_ & _ & _ & _ & _ & Key & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ M system_keeps_cache_pointer At)),Name in Key.
injection Key as <-.
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) body sys _ _ M system_keeps_cache_pointer Visit));exact Name. }
specialize(Layout world item Cache).
destruct(returning_merge_stages before mark (path_code _ _ M _ _ At) Inc)
as(build & mid & en & z & ret & Br & Run & Fb & Er & Fe & Done & Fz & Time).
destruct(Merge world item Cache Place Layout Work build mid Br Fb Run)as(next & Data & Finish).
destruct(evaluate_invariants _ _ _ _ Run)as(Db & _ & Bb & _).
assert(Dom:memaddrs mid=memaddrs before)by exact(eq_trans Db(f_equal (@memaddrs 64 HostMemory.HostMemory)Fb)).
assert(Byte:be mid=be before)by exact(eq_trans Bb(f_equal (@be 64 HostMemory.HostMemory)Fb)).
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & Gap).
pose proof(scan_data_extend mid world bs (n2w 88) (history_cut arr) _ (scan_high_arrays (history_cut arr) next)
next Data (fun p k J _=>J))as Next.
destruct(Finish en z ret Er Fe Done Fz Time)as(w & hp & old & others & region & Early & Late & Keep & Fw & Top).
assert(Frame:owns_kept region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Inc)as(D & _ & E & _).
assert(Min:88<=w2n(n2w 88:word 64))by(change(w2n(n2w 88:word 64))with 88;lia).
exists before,mark,packet;refine(conj At(conj Out(conj Inc _))).
exact(merge_cache_post start mid mark w bs (n2w 88) (history_cut arr) tx arr hp old others region world next packet
Min ltac:(rewrite history_cut_end by lia;lia) ltac:(lia) End Work W
Next
Gap Early Late (eq_trans D(eq_sym Dom))(eq_trans E(eq_sym Byte)) Frame (eq_trans Fw(eq_sym Fz)) Top).
Qed.
End Qz3262.

Module Qz3263.
Import Qz2c29.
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
Import extra.
Import HostMemory.
Import Qz1ef9 Qz1c09 Qz2698 Qz267a Qz17c Qz1b3 Qz1b4 Qz189a Qzf46 Qzf Qz18 Qz2ac Qz306c Qz5 Qz670 Qzc08 Qz159.
Import Qz31d4 Qz3220 Qz21ab Qzc0d Qzed2 Qze96.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3221 Qz3262 Qz2697 Qz273e.

Lemma history_buffer_high bs buf item (arr:word 64):
88<=w2n bs ->w2n bs<=w2n arr ->cache_buffer_order bs buf item ->
forall p k,scan_high_arrays (history_cut arr) item p k ->w2n buf+64<=w2n p.
Proof.
intros Low Order Gap p k (Seg & High).
specialize(Gap p k Seg);pose proof(history_cut_end arr ltac:(lia));lia.
Qed.

(* Strengthen the existing prefix induction by supplying the end of the
   builder key buffer as the lower bound for inherited arrays. Only the
   numeric bound changes. The proof never loads from the shifted address. *)
Theorem history_buffer_prefix (start sys head:S) lower bs arr tx packet (buf:word 64):
mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->
entry_cache start sys bs arr ->
(forall h w q,heap_ptr_at sys h ->witness_storage_cache sys h w q ->cache_buffer_order bs buf q) ->
(exists w q,live_cache sys w q /\witness_storage_cache head tx w q) ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
exists ws item,live_cache x ws item) ->
packet_growth head lower packet ->
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->history_bands bs arr tx packet item /\cache_buffer_order bs buf item.
Proof.
intros M Low Ord Arr Before After (h & w & q & H & Work & Cache & Placed & Layout) Order Id Live Grow.
set(base:=n2w(w2n buf-64):word 64).
assert(E:w2n base+128=w2n buf+64).
{ unfold base;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia. }
assert(Entry:entry_cache start sys bs base).
{ exists h,w,q;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros p k Seg;destruct(Layout p k Seg)as[A|[B R]];[now left|].
pose proof(Order h w q H Cache p k Seg);right;split;[lia|exact R]. }
intros x Pr On Time ws item Ready.
pose proof(history_bands_prefix start sys head lower bs base tx packet M Low ltac:(lia) ltac:(lia) After
Entry Id Live Grow x Pr On Time ws item Ready)as Bands.
split;intros p k Seg;specialize(Bands p k Seg);lia.
Qed.
End Qz3263.

Module Qz3264.
Import Qz24b3.
Import Qz2c05 Qz31f4.
Import Qz129f.
Import Qz31f8.
Import Qz30c9.
Import Qz306c Qz3222.
Import Qz3229.
Import Qz3226 Qz2c27.
Import Qz322a.
Import Qz322d.
Import Qz2c29.
Import Qz2c1c Qz3075.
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
Import Qzd65 Qz182f Qz1f4f Qz1c3 Qz8b7 Qz3 Qz1 Qz1e6f Qz1393 Qz1898 Qz44f Qz1b4 Qz23 Qzf46 Qzf Qz18 Qz1da Qz5d5 Qzd78 Qz81 Qz22f1 Qz3220 Qz325f Qz3260 Qz31d8 Qz316a Qz2f9d Qz3061 Qz234d Qz2f7a Qz303c Qz3193 Qz30e8 Qz30e9 Qz2faa Qz321 Qz3b4 Qz60b Qze3 Qze97 Qzf0d Qz5 Qz1e Qz8f2 Qz5ff Qz22e7.
Import Qz206a Qz31b2.
Import Qz127b Qz8b1 Qz54.
Import Qz3068 Qz234e.
Import Qzd52 Qz2ac Qz31d9 Qz31db Qz31d5 Qz306b.
Import Qz3221 Qz1c09.
Import Qz3238.
Import Qz3263 Qzc0d Qz159.
Import Qz3225.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Prefix-only portion shared by the fuel induction and publication. *)
Lemma history_storage_motion input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns (Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached Qz1e.entry_call start driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
payment_meter_origin head lower Live ->
receipt_root_query head msg owns ->
(forall x,reached driver head frame_loop x ->creation_journal_names x log) ->
(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x) ->
(forall x,live_history Live head x ->enters_loop frame_guard x=true ->lower<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
payment_light_sites start lower ->launch_storage_ready start lower ->
packet_writer_regions head lower bs tx msg fence first Live ->
rollback_heads_from start(high+1) ->clean_residuals start high ->
payment_packets start head lower bs tx msg fence first Live /\
storage_buffers head (lower+1) Live /\
history_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
motion_writer_steps start head lower bs pl rows n bo arr tx log buf msg fence first Live /\
storage_transitions start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start lower Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Packets:payment_packets start head lower bs tx msg fence first Live).
{ intros x Hist On Time;exact(proj1(proj2(Heads x Hist On ltac:(lia)))). }
assert(Buff:storage_buffers head (lower+1) Live).
{ intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev ActiveAt.
destruct(proj1(proj1(Heads x Hist On ltac:(lia))))as(e & r & tail & root & stack & Exec & _ & _ & _ & _ & Buf & _).
change(placed_frame_buffer(state_frame a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold active_child in E,ActiveAt.
rewrite(f_equal (@globals 64 _) Same:globals a=globals x),E in ActiveAt;injection ActiveAt as <-;exact Buf. }
pose proof(storage_from_cleanup input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Clean Site (N.le_refl _) Geo ltac:(destruct Geo as(_ & _ & _ & Last & _);lia))as Actions.
pose proof(dispatch_storage_motion input ctxt s0 k head high high bs pl rows n bo arr tx log buf msg fence first floor owns Live
D Site (N.le_refl _) U P Bound Geo Front Query Journal Tables (fun x H O T=>Heads x H O ltac:(unfold lower;lia)) Light LaunchReady Regions Actions)as Main.
pose proof(history_writer_motion start head lower bs pl rows n bo arr tx log buf msg fence first Live Main)as Writers.
destruct(history_writer_parts start head lower bs pl rows n bo arr tx log buf msg fence first Live
M Fuel Buff Writers)as(Rest & Move).
pose proof(memory_transitions input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site U P Front Before After Rest)as Steps.
exact(conj Packets(conj Buff(conj Writers(conj Main Steps)))).
Qed.
End Qz3264.

Module Qz3265.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c BBCopy Qz20cf Qz20d0 Qz2093 Qz20ab Qz20d1 Qz20c4 Qz20f8 Qz2092 Qz1bf4 Qz20c7 Qz20cc Qz20d3 Qz20d4 Qz8b7 Qzd4 Qz3 Qz1c1f Qz450 Qz189f Qz44f Qzfb0 Qzd7b Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8b1 Qz1305 Qz189a Qzd52 Qzf46 Qzf Qz18 Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz248f Qz5d5 Qz10 Qz81 Qz54 Qz55 Qz31f3 Qz3061 Qz234d Qz248c Qze3 Qz5 Qz1e Qzc Qz12c1 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate.

Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Expose only the pending cases, sharing the same live facts at each cut. *)
Definition history_pending_edges (start head:S) lower (Inv Extra:S->Prop) (pending:S->S->N->Prop):=
forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->live_history Inv head x ->Inv x ->Inv y ->
past_meter head (clock y) ->Extra x ->guest_arenas x ->
forall base credit,metered_frame x base credit ->credit<=30000002 ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->
pending(dec_clock x)y j ->aligned_at y base /\uncovered_debit x y credit.

Theorem history_account_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n tx ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active (fun s t j=>tstore_pending s t j bs tx) ->
history_meter_edges start head lower Inv Active.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Journal After Active Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work)as TailDebit.
destruct Heads as((Bank & Keys) & (Full & Floors & Owner & Order) & Target & J).
destruct(packet_owner_reserved start x bs tx msg fence first Full Floors Owner)as((_ & C) & _).
destruct(J Prefix Lx (dec_clock x) eq_refl)as(Tables & _ & _ & _ & Warm & Core & _).
pose proof(handles_from_core _ _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)as Ix.
pose proof(declaration_base _ _ _ D:base_addr start=n2w sourceBase)as Base.
assert(LogStep:log_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit).
{ clear Pending;intro Pending;rename TailDebit into Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (tstore_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in GlobalTime;exact(N.le_trans _ _ _ GlobalTime(evaluate_clock _ _ _ _ E)). }
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(initialized_tstore_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first lower
D M Base Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) Low U P Journal After Fr Gap A (proj1(proj1(proj2 IH))) Fe Call).
}
assert(Other:account_pending(dec_clock x)y j bs tx ->aligned_at y base /\uncovered_debit x y credit).
{ clear Pending;intro Pending;rename LogStep into Other.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(proj1(proj1 Pending))as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In & Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (log_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
pose proof(f_equal (@memory_globals _)Frame)as Eq.
pose proof(xinv_data x en root stack ev rec tail l Nest Eq (f_equal (@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(buffer_data_transfer x en ev Eq Buf)as Ben.
assert(Aen:guest_arenas en)by(change(guest_arenas(state_frame en));rewrite Frame;exact Arena).
pose proof(proj1(meter_ranges x en (ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(copy_cells en ev Ben Aen (Ready ev(proj1(proj1(proj1 Xen)))))as(H32 & H64 & Limit & _).
exact(log_meter_dispatch start en u root stack ev rec tail l (w2n b) _ _ M Caller Log Fe (path_mapped _ _ _ _ M Caller)
Nest Xen Ben Aen (load_cell_word _ _ _) H64 Limit ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned) Call).
}
destruct(classical_dec(cleanup_step(dec_clock x)y j))as[Done|NC].
- apply Other;split;[split;[exact Pending|contradiction]|contradiction].
- destruct(classical_dec(self_pending(dec_clock x)y j bs tx))as[Rest|Hit].
+ clear Pending;rename Rest into Pending.
pose proof(proj1 Pending)as[Done|(_ & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
destruct(classical_dec(exists op,eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(account_opcode op))))as[(op & Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as <-;exact(No(ex_intro _ h H)). }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(meter_ranges x en (ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(account_dispatch_metered op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D M Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) GlobalTime Ready (buffer_data_transfer x en ev (f_equal (@memory_globals _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))
Sponge U P (eq_trans Fe (eq_trans(eq_sym Fetch)Hit)) Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
+ pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct Pending as[Done|(NCl & pc & b & Pc & Fetch & NE & NS & W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as <-;contradiction. }
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).

refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:active_child x a)by(change(active_child(state_frame x)a);rewrite <-Frame;exact A).
destruct(Ready a Ax)as(cm & target & Lim & Ptr & Tgt & Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
unfold gas_cell;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(self_dispatch_metered input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D M Caller Nest Rdy (conj Xa(conj Ca(fun _ _=>eq_refl)))
(indexed_stack_transfer (dec_clock x)en ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Frame (conj(proj1 Live)Ix))
Sponge U P Fee Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qz3265.

Module Qz3266.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz2093 Qz20b0 Qz20c4 Qz2092 Qz1bf4 Qz20cc Qz1eea Qz20c8 Qz20d4 Qz1f4d Qz8b7 Qz3 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz189a Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2c Qz5d5 Qz10 Qz15af Qz81 Qz54 Qze3 Qz5 Qz15ac Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import Qz20d5 Qz20f8 Qz3265 Qz3061 Qz234d Qz306b Qz3068 Qz450 Qz22f1 Qz248f Qz1f0d.

Theorem history_sload_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
(forall cut,lower<=cut ->past_meter head cut ->
forall x,live_history Inv head x ->enters_loop frame_guard x=true ->cut<clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
history_pending_edges start head lower Inv Active (fun s t j=>sload_pending s t j bs tx) ->
history_pending_edges start head lower Inv Active (fun s t j=>tstore_pending s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Active Cache Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
pose proof(declaration_base _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj (sload_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(proj2(proj2(proj2 Heads)) Prefix Lx (dec_clock x) eq_refl)as(_ & _ & _ & _ & Warm & _).
refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
assert(Iter:reached main sys frame_iteration(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(initialized_sload_dispatch input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak lower
D M Base Sys (reached_trans _ _ _ _ _ _ Iter LocalSite) Fr Gap A L TimeSys U P
_ Fe Call).
pose proof(Cache (clock y) ltac:(lia) Past x Hist On ltac:(lia) ev rec tail Cs)as Stored.
pose proof(proj1(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x en _ Frame Stored))as Owner.
intros kb Kb.
destruct(receipt_cache_at_dispatch input ctxt s0 k en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Caller Owner Kb)
as(_ & ws & item & _ & Workspaces & _ & _ & _ & CacheEn & Apart).
exists ws,item;exact(conj Workspaces(conj Apart(cache_frame_eq en (state_frame en) ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first eq_refl CacheEn))).
Qed.
End Qz3266.

Module Qz3267.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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

Import Qz4f5 Qz1bf6 Qz2142 Qz2144 Qz2273 Qz27ee Qz27ef Qz2b7c Qz24c2 Qz1c24 Qz105f Qzd4 Qz3 Qz232e Qz1eef Qz3c9 Qz1899 Qz188a Qz1531 Qz1a9 Qz4a Qzde Qz2c8 Qz8b1 Qz127b Qz23 Qz1c2d Qz1aad Qz11ff Qz473 Qz1715 Qz1c29 Qz1bef Qz1c2b Qz2307 Qz232f Qz18 Qz186f Qz2ac Qz123e Qz81 Qz54 Qz55 Qz1483 Qze3 Qz5 Qz1010 Qz1e Qz3b9 Qz3c3 Qz8f2 Qz6ac Qz2306.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem store_light_meter {F}(s h t:state 64 F) ev rec kb bs lower r:
mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
table_store_frames s h ev rec lower ->
qbb s ev rec h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->qbb s ev rec t /\spendable t ev<=spendable h ev /\
(forall w,sstore_word ev w ->w2n rec<=w2n w ->memory t w=memory h w).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
set(P:=fun x:state 64 F=>qbb s ev rec x /\spendable x ev<=spendable h ev /\
(forall w,sstore_word ev w ->w2n rec<=w2n w ->memory x w=memory h w)).
refine(mapped_lexical_check opcode h P sstore_leaf sstore_calls M _ _ _ sstore_checked r t (conj Live (conj (N.le_refl _) (fun _ _ _=>eq_refl))) Run _).
- intros x y Mx Eq D B (Q & Old & Protected);split;[exact(qbb_data s x y ev rec Eq Q)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(conj Old Protected).
- intros q Check x o z L (Q & Old & Protected) Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz55.read_only Qz54.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(qbb_data s x z ev rec(read_only_sound _ NoCalls q Read x z o (lreach_code _ _ _ _ (proj1 M) L) Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(refund96_keep x z s ev rec _ _ o _ (or_introl eq_refl) Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply(sstore_leaf_credit_word h x z ev q o _ (proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !frame_slot_offset in E by lia;lia. }
split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
apply(sstore_leaf_credit_word h x z ev q o w (proj1 M)(proj1 Px)Fr Check L Body Flow).
apply Away;cbn[List.In];tauto. }
rewrite(spendable_fields x z ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L (Q & Old & Protected) En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
split;[exact(qbb_data s x z ev rec Eq Q)|unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory x);exact(conj Old Protected)].
+ split.
2:{ split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
exact(sstore_frame_word x z ev f args body ls rt o Mx Fr (proj1(proj1(proj1(proj1 Q)))) Gas En Body Flow w Away). }
exact(N.le_trans _ _ _ (sstore_frame_meter x z ev rec site f args body ls rt o Mx Fr (proj1(proj1(proj1 Q))) Gas Here En Body Flow) Old). }
apply member_name_in in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(stack_inv_q opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
* exact(credit_inv_light opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
* exact(charge_inv_q opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z /\memory z addr=memory x addr).
{ intros addr A.
pose proof(executing_stack_floor x ev rec(proj1(proj1 Q)))as Floor.
destruct W as[<-|[<-|W]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G & Words).
split;[|apply Words;right;lia].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)(proj1 Mx) (All _ _ At)
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
split;[|apply Words;right;lia].
refine(high_keys_banks s x z ev rec Fr Gap _ _ (proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G & Words).
exact(conj(high_keys_banks s x z ev rec Fr Gap G Words (proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec (N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros w Away High;exact(eq_trans(proj2(Keep w High))(Protected w Away High)). }
rewrite(spendable_fields x z ev (Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old.
- destruct r;exact Good || contradiction.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem store_initialized_meter input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec ->
(active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev) /\
(forall w,sstore_word ev w ->scratchStart<=w2n w ->w2n rec<=w2n w ->
handler_outside ev rec w ->memory t w=memory s w).
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(dispatch_key_limits input ctxt s0 k s D Site)as(bs & kb & Bs & Key & Fit & Fits).
assert(Handler:forall h z r,reached frame_dispatch_call s(function_body guestFn_op_sstore)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sstore,h)=(r,z) ->finish_or_error r ->
qbb s ev rec z /\spendable z ev<=spendable h ev /\
(forall w,sstore_word ev w ->w2n rec<=w2n w ->memory z w=memory h w)).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as Live.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(store_light_meter s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _ (Frames h At E) Live Body Flow ltac:(lia)).
- rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key.
- intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site Path)as(b & B & Sk).
rewrite(dispatch_block_same s u _ (proj1 Ms) Path),Bs in B;injection B as <-;exact Sk.
}
split.
- refine(sstore_meter_call frame_dispatch_call s s t ev rec (reached_root _ _) Fetch Ms Fr Gap _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q & Pay & _).
exact(conj(proj1(proj1(proj1 Q)))Pay).
- intros w Away High Level Outside.
refine(sstore_word_call frame_dispatch_call s s t ev rec w (reached_root _ _) Fetch Ms Fr Gap Outside _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q & _ & Keep).
exact(conj(proj1(proj1(proj1 Q)))(Keep w Away Level)).
Qed.
End Qz3267.

Module Qz3268.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz2093 Qz20b0 Qz20c4 Qz2092 Qz1bf4 Qz20cc Qz1eea Qz20c8 Qz20d4 Qz1f4d Qz8b7 Qz3 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz8b1 Qz189a Qzf46 Qzf Qz18 Qz1da Qz2e5 Qz2c Qz5d5 Qz10 Qz15af Qz81 Qz54 Qze3 Qz5 Qz15ac Qz1e Qzc Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import Qz20d5 Qz20f8 Qz3265 Qz3061 Qz234d Qz306b Qz3068 Qz450 Qz22f1 Qz248f Qz1f0d.

Import Qz2ac Qz1af9 BBPc Qz208f Qz27ed Qz189e Qz2f7a Qz2466 Qz31b3 Qz2332 Qz3267 Qz188a Qz127b.
Import ListNotations.

Definition history_store_pending (s t:state 64 HostMemory.HostMemory) j bs tx:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[71;240;241;242;244;245;250;255] /\(w2n b=71 ->~selfbalance_ready s bs tx)).

Theorem history_store_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
payment_seeds start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active (fun s t j=>history_store_pending s t j bs tx) ->
history_pending_edges start head lower Inv Active (fun s t j=>sload_pending s t j bs tx).
Proof.
intros D start main M Sys Path Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=85))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS(conj _ Self)))))].
cbn[after_sload List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
destruct(proj2(proj2(proj2 Heads)) Prefix Lx (dec_clock x) eq_refl)as(_ & _ & _ & _ & Warm & _).
assert(Inside:reached driver head frame_iteration(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop (while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(iteration_launch_results_pc _ head(dec_clock x)y C Inside Run)
as[Fin|(q & result & Q & Loc & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(NoPrice:~priced_stack_at a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(payment_unpriced_byte b _ ltac:(lia) ltac:(lia) ltac:(lia) Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)packet_writers)by(rewrite Code;cbn[packet_writers List.In];do 6 right;left;reflexivity).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia) Bank Work pc result b AS NC N1 N2
(fun X=>Skip(proj1 X)) NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(sstore_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call Exact.
destruct(active_warm_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x)en Frame Warm)
as(child & r & aa & ak & Fr & Lo & Gap & Stack & L).
assert(A:aligned_stack en ev rec).
{ change(aligned_stack(state_frame en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E & R & _).
pose proof Stack as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
change(en=a)in Exact;subst en.
assert(Memory:store_memory (lower+1) a ev rec)by(exact(Cells ev rec (proj1 A) Fr Gap)).
unfold w2w in Fe;rewrite Code in Fe.
refine(store_initialized_meter input ctxt s0 k a u ev rec (lower+1) D Caller Fe Call ltac:(lia) (proj1 A) _ Fr Gap _).
- change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buf.
- exact(store_sites_warm input ctxt s0 k a ev rec (lower+1) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Caller (proj1 A) Fr L Memory).
Qed.
End Qz3268.

Module Qz3269.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz20b0 Qz20c4 Qz2092 Qz20a1 Qz20c7 Qz20cb Qz1f4d Qz8b7 Qzd4 Qz1c1f Qz1893 Qz189e Qz188a Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz127b.

Import Qz20cc Qz27e5 Qz20d5 Qz27dd Qz229a Qz21bc Qz21be Qz1ebf Qz1aac Qz133e Qz129f.

Import Qz15af Qz15ac Qz3265 Qz3268 Qz3061 Qz234d Qz248c Qz2fac Qz2faa Qz2fa5 Qz234c Qzf0d Qz248f Qz133c Qz1bf4.

Definition history_call_pending (s t:state 64 HostMemory.HostMemory) j:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[240;241;242;244;245;250;255]).

Theorem history_target_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first owns (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
receipt_root_query head msg owns ->
(forall x,Inv x ->runtime_tables_owning x bs tx msg fence first owns) ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active history_call_pending ->
history_pending_edges start head lower Inv Active (fun s t j=>history_store_pending s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Query Tables Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In & Self)];[exact(Other(or_introl Done))|].
destruct In as[Code|OtherIn].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS OtherIn))))]. }
destruct Heads as((Bank & Keys) & (Full & Floors & Owner & Order0) & Targets & J).
destruct(packet_owner_reserved start x bs tx msg fence first Full Floors Owner)as((_ & C) & _).
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
refine(writer_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(J Prefix Lx en Frame)as(T & Sponge & _ & _ & (child & r & aa & ak & Fr & Small & Gap & St & L) & Core & Links & _).
pose proof(handles_from_core _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Target:receipt_readable_target bs tx msg fence first x ev).
{ destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
- exact(saved_target_readable x bs tx msg fence first ev rec tail Cs Keys Saved).
- exact(receipt_origin_readable head x bs tx msg fence first ev owns Query (Tables x Lx)
(target_from_stack head bs msg x ev rec tail (proj1 Targets) Cs Missing)). }
destruct(Target)as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal (@memory 64 _) Frame).
assert(Key:separated_block_account_key bs target \/created_key en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(created_key_regions x en bs tx msg fence first target _ A).
apply(regions_frame x x en _ _ _ _ _ Frame);intros pred H;exists pred;auto. }
pose proof(proj1(Links bs tx Bs Ts))as F.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit (while_body_run _ _ _ w G Pos Tick)) Inside)as Hit.
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
unfold w2w in Fe;rewrite <-Code in Fe.
exact(self_meter_site input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first cm target aa ak
D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold gas_cell;rewrite Mem;exact Ptr)
ltac:(unfold gas_cell;rewrite Mem;exact Tgt) Key (conj Xa(conj Ca(fun _ _=>eq_refl)))
(conj St Ix) Sponge U P Fe Call ltac:(lia) ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qz3269.

Module Qz326a.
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
Import Qz1cfc Qz224d Qz24da Qz27df Qz2212 Qz24c3 Qz21f9 Qz2276 Qz2249 Qz2217 Qz24d3 Qz24d5 Qz22eb Qz1f47 Qz24d9 Qzd4 Qz3 Qz1893 Qz44f Qz1a9 Qz4a Qz1376 Qz8b1 Qz127b Qz23 Qz24e6 Qz1aac Qz473 Qz1be2 Qz24e7 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz54 Qze3 Qz5 Qz12ab Qz1010 Qz1e Qz3c3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Theorem indexed_destruct_credit input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached Qz1e.entry_call boot main start ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reserved_log s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->state_frame h=state_frame s ->
evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
spendable t ev<=spendable h ev /\gas_cell t ev 32=gas_cell h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(destruct_high_words input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
exact(upper_emit_call input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D (reached_trans _ _ _ _ _ _ Sys Hit) Fr Eh Packet Header
(proj1(Prefix _ (or_introl(or_introl eq_refl)))) At Here En Call p Above).
- destruct(indexed_readable_destruct_deletion_input input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(deletion_call_records s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(destruct_clear_flow h t ev r lower (ev+n2w 32)%w (path_mapped _ _ _ _ M Hit) Eh Fr _ ltac:(lia) _ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L (ev+n2w 32)%w ltac:(lia)). }
refine(destruct_meter_flow h t ev r lower (path_mapped _ _ _ _ M Hit) Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem initialized_destruct_meter input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
destruct_fields s ev rec ->placed_frame_buffer s ev ->
(active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\
gas_cell t ev 32=gas_cell s ev 32 /\observed_equal s t ev rec.
Proof.
intros D start U P Site Fetch Run Time Fields Pb.
pose proof(light_destruct_dispatch input ctxt s0 k s t ev rec lower D U P Site Fetch Run Time Fields Pb)as Saved.
destruct Fields as
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B0 & Loc & Init & Journal & Log & Apart).
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(indexed_destruct_credit input ctxt s0 k frame_dispatch_call s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms (reached_root _ _) Fetch B0 Loc Order Floor Cut Init Journal Log)as Pay.
rename B0 into Live.
pose proof(proj1(proj1(proj1(proj1(proj2 Live)))))as St.
destruct(nested_frame_geometry _ _ _ (proj1 Live))as((Fr & Gap & _) & _).

split.
- refine(simple2_credit_dispatch 255 (or_intror(or_introl eq_refl)) frame_dispatch_call s s t ev rec St (reached_root _ _) Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached frame_dispatch_call s (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(state_frame s)ev);rewrite <-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+ refine(proj2(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) frame_dispatch_call s s t ev rec (ev+n2w 32)%w St (reached_root _ _) Fetch Ms Fr Gap _ _ Run)).
* pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
* intros h y r Hit Eq Eval Good.
change(reached frame_dispatch_call s (function_body guestFn_op_selfdestruct) h)in Hit.
change(evaluate((function_body guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
change(gas_cell y ev 32=gas_cell(state_frame s)ev 32);rewrite <-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+ exact(proj2(proj1 Saved)).
Qed.
End Qz326a.

Module Qz326b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1af9 BBPc Qz1cfc Qz27f7 Qz20b3 Qz208f Qz22eb Qz3 Qz1a9 Qz1b9 Qz1b3 Qz1b0 Qz8c Qz127b Qz189a Qz24e7 Qz18 Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz15af Qz81 Qz54 Qz55 Qz326a Qz3265 Qz3269 Qz3061 Qz2466 Qz2f7a Qz31b3 Qze3 Qz5 Qz12ab Qz15ac Qz1e Qzc.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.

Lemma destruct_fields_frame (s t:state 64 HostMemory.HostMemory) ev rec:
state_frame t=state_frame s ->destruct_fields s ev rec ->destruct_fields t ev rec.
Proof.
intros Eq (root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B & Loc & Init & Journal & Log & Apart).
exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b.
destruct(bal_inv_frame s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
as(N & (X & Res & _) & Rest).
split;[exact(conj N(conj(conj X(conj Res(fun _ _=>eq_refl)))Rest))|].
split;[exact(readable_target_frame bs tx msg fence first s t ev Eq Loc)|].
split;[exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq) Init)|].
split;[now rewrite(f_equal (@globals 64 _)Eq:globals t=globals s)|].
split;[exact(reserved_log_transfer s t bs tx msg fence first ev Eq Log)|].
change(log_tail_apart(state_frame t)ev tail);rewrite Eq;exact Apart.
Qed.

Definition history_launch_pending (s t:state 64 HostMemory.HostMemory) j:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[240;241;242;244;245;250]).

Theorem history_destruct_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active history_launch_pending ->
history_pending_edges start head lower Inv Active history_call_pending.
Proof.
intros D start main M Sys Path U P Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=255))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(buffer_prefix_reached head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Inside:reached driver head frame_iteration(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop (while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(iteration_launch_results_pc _ head(dec_clock x)y C Inside Run)
as[Fin|(q & result & Q & Loc & RunCall & EndClock)].
{ exfalso;apply NC;destruct Fin as(mid & fin & Reach & Sel & Done1 & Fm & FinRun & ->).
destruct(source_work_total statement_steps frame_finish_select mid)as(j' & J').
apply(cleanup_actual_cost(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as <-.
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(NoPrice:~priced_stack_at a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(payment_unpriced_byte b _ ltac:(lia) ltac:(lia) ltac:(lia) Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)packet_writers)by(rewrite Code;cbn[packet_writers List.In];do 19 right;left;reflexivity).
pose proof(payment_writer_short (dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(payment_writer_exclusions _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof(proj1(proj2(proj2 Light)))as Writes.
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia) Bank Work pc result b AS NC N1 N2
(fun X=>Skip(proj1 X)) NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(destruct_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Fields:destruct_fields en ev rec).
{ apply(destruct_fields_frame a en ev rec Frame).
exact(Cells ev rec Live Fr Gap). }
unfold w2w in Fe;rewrite Code in Fe.
refine(initialized_destruct_meter input ctxt s0 k en u ev rec lower D U P Caller Fe Call ltac:(lia) Fields _).
change(placed_frame_buffer(state_frame en)ev);rewrite Frame;exact Buf.
Qed.
End Qz326b.

Module Qz326c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz4f5 Qz2824 Qz1bf4 Qz2836 Qz2837 Qz2825 Qz2821 Qzfd3 Qz1af7 Qzd4 Qz3 Qzfb0 Qz4a Qzde Qz2c8 Qz473 Qz1b51 Qz1bee Qze0 Qz1b27 Qz18 Qz872 Qz179 Qze89 Qz47a Qze1 Qz31e Qz81 Qz55 Qz1cc Qz5 Qz3b9 Qz3c3 Qzf9 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Pricing only needs the active frame and a frame rule above the continuation. *)
Definition light_pricing_writes (h:S) f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
calls_here site f args ->reached(started_prefix(function_body f0))h site x ->
rjbL x ev rec x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Section Pricing.
Context (s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:light_pricing_writes h f0 ev rec.

Local Definition running (limit:N)(y:S):=access_view s ev rec y /\spendable y ev<=limit.
Local Lemma moved limit y z:memory_globals z=memory_globals y ->running limit y ->running limit z.
Proof.
intros E (V & Y);split;[exact(access_view_data s y z ev rec E V)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.

Local Lemma price_step limit f:middle_calls f=true ->
forall site y args b ls rt z val,calls_here site f args ->
reached(started_prefix(function_body f0))h site y ->running limit y ->
Qz81.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At (V & Y) Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank & Bf & Ga) & Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
split.
+ split.
* split;[exact(banked_stack_invocation _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* exact(proj2(aligned_writer _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At (conj Sx Len) Enter Body Good)).
+ pose proof (charge_credit_call ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At (site_child _ _ _ _ _ _ _ Here Enter)) Body)as Down.
exact(N.le_trans _ _ _ (proj2(Down (proj1(proj1 Sx))))Y).
- destruct(Writers site g args y b ls rt val z ltac:(intuition congruence) Here At
(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)) Enter Body)as(((Sz & _) & Bz) & Keep).
assert(High:forall i,i<=192 ->memory z (ev+n2w i)%w=memory y (ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,cell_nat,gas_cell;rewrite !High by lia;exact Y].
split;[|exact(len_aligned_keep y z ev Len (High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma request_budget target x u p:
reached(started_prefix(function_body f0))h p x ->
caller_path request_mark target u p x ->prefix_gas request_mark middle_calls p=true ->
access_view s ev rec x ->access_view s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(prefix_price_sound (running(spendable x ev)) _ _ _ _ _ _ _ _ _ _ Walk Check Visit (conj Seed (N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal (@memory_globals _)E)).
- exact(price_step _).
Qed.

Lemma fault_budget err x u p:
reached(started_prefix(function_body f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas (evm_free evm_quiet_fn) debit_names p=true ->
access_view s ev rec x ->access_view s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,memory_globals z=memory_globals y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)
by(intros y z E _ _;exact(moved _ y z E)).
refine(prefix_fault I _ _ _ debit_names _ _ (proj1 M) (evm_free evm_quiet_fn) (fun _ A=>A) p Check x u err Visit Walk
(conj Seed (N.le_refl _))).
- intros y z E;exact(moved _ y z (f_equal (@memory_globals _)E)).
- intros f Name.
unfold debit_names in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+ exact(price_step _ f Name).
+ intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qz4f5.arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z (charge_exception_unchanged (set_locals ls(dec_clock y)) z _ _ Cy Body) D B Iy).
+ exfalso;exact(evm_free_sound(b,set_locals ls(dec_clock y))Cy(quiet_callee y f args b ls rt Cy Enter(debit_quiet f Name Other))_ _ Body val eq_refl).
Qed.
End Pricing.
End Qz326c.

Module Qz326d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qzf0c Qz3 Qz188a Qz1a9 Qzde Qz2c8 Qz480 Qz127b Qz23 Qz2e97 Qz24f3 Qz18 Qz872 Qz2ac Qz5d5 Qz81 Qz54 Qz326c Qz302d Qze3 Qze97 Qz5 Qz1e Qz2072 Qz1345 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Lemma quiet_pricing_writes input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->placed_frame_buffer a ev ->guest_arenas a ->
runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->state_frame h=state_frame a ->
light_pricing_writes h (opcode_decl op) ev rec.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:launch_fn op=opcode_decl op)by(destruct Lop as[->| ->];reflexivity).
pose proof(inner_dispatch_read input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args x p ls rt val z KindW Here At Ix Enter Eval.
assert(W:member_name setup_writers f=true)by(destruct KindW as[->|[->| ->]];reflexivity).
assert(Ne:f<>strlit "extend_memory")by(destruct KindW as[->|[->| ->]];discriminate).
exact(early_record_writer input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At Ix Enter Eval Logic.I).
Qed.
End Qz326d.

Module Qz326e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2835 Qz2822 Qz2823 Qz2824 Qz2820 Qz2817 Qz27e2 Qz2836 Qz2828 Qz2821 Qz2829 Qzd7f Qz142c Qz1ac0 Qz3 Qz188a Qzfb0 Qzde Qzfc Qz8b1 Qz480 Qz127b Qz1b51 Qze0 Qz18 Qz179 Qze89 Qze6a Qz2ac Qz81 Qz54 Qz55 Qz326c Qz1cc Qz5 Qz3c3 Qz176 Qzf9 Qz1b4c Qz1941 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma light_priced_request (s:S) h op ev rec x:
let f0:=opcode_decl op in let body:=function_body f0 in let pre:=started_prefix body in
(op=244 \/op=250) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_pricing_writes h f0 ev rec ->
len_aligned s ev ->
caller_path request_mark (request_site(reserve_tail body)) x body h ->
access_view s ev rec x /\spendable x ev+100<=spendable s ev.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target (fun p=>started_mark p ||request_mark p) [] body=Some(request_site(reserve_tail body)))
by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(price_request_path _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target (fun p=>request_mark p ||access_mark p) [] pre=Some(access_region(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P A eq_refl)as(u & Early & Rest).
assert(Pre:prefix_gas access_mark before_access_calls pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(prefix_rel_sound (credit_rel ev) (credit_refl ev) (credit_trans ev) _ _ _
(fun f=>operand_credit (before_mark access_mark pre) h ev f Mh Fr) _ _ _ _ _ Early Pre (reached_root _ _))as Kept.
destruct(Kept E)as(Eu & I).
change(spendable u ev<=spendable(state_frame h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:pricing_mark (after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target (fun p=>pricing_mark p ||access_mark p) [] pre=Some(access_region(after_access pre)))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target (fun p=>request_mark p ||pricing_mark p) [] pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:request_mark (after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P B Off)as(v & Init & Walk).
destruct(split_before_stop _ _ _ _ _ _ _ Init A2 eq_refl)as(w & Entry & Debit).
assert(u=w)by exact(caller_path_deterministic _ _ _ _ _ _ Early Entry);subst w.
pose proof(price_debit u v ev _ (path_mapped _ _ _ _ Mh Visit) Fr Eu Mark Debit)as Fee.
assert(Check:prefix_gas request_mark middle_calls (after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(access_cut_frame _ _ _ _ _ Init)as(y & Eval & Same).
assert(V:access_view s ev rec v).
{ apply(access_view_data s y v ev rec (f_equal (@memory_globals _)(eq_sym Same))).
refine(access_start_view h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(access_view_data s s h ev rec (f_equal (@memory_globals _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
destruct(request_budget s h f0 ev rec Mh Fr Gap Writers _ v x _ (cut_path_reaches _ _ _ _ _ Init) Walk Check V)as(End & J).
split;[exact End|lia].
Qed.

Lemma light_priced_early (s:S) h op ev rec t err:
let f0:=opcode_decl op in let body:=function_body f0 in let pre:=started_prefix body in
(op=244 \/op=250) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_pricing_writes h f0 ev rec ->
len_aligned s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->launch_fault s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:access_view s ev rec h).
{ apply(access_view_data s s h ev rec (f_equal (@memory_globals _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,access_view s ev rec z ->spendable z ev<=spendable h ev ->launch_fault s z ev rec).
{ intros z (((((Ez & Cz & Em & _) & _) & Obs) & _) & Al) Pay.
change(spendable z ev<=spendable(state_frame h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target pricing_mark [] pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ h) Run)as[Early|(v & last & Init & Site & Body)].
- apply(Final t).
+ assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(access_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+ exact(access_start_credit h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(caller_path_exit_frame _ _ _ _ _ Init _ _ Body)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(access_cut_frame _ _ _ _ _ Init)as(y & Eval & Same).
assert(V:access_view s ev rec v).
{ apply(access_view_data s y v ev rec (f_equal (@memory_globals _)(eq_sym Same))).
exact(access_start_view h y s ev rec f0 Kind Mh Fr Gap Start Eval). }
destruct(fault_budget s h f0 ev rec Mh Fr Gap Writers err v last _ Site Body (reflected_fault_prefix f0 Kind) V)as(Keep & J).
change(launch_fault s (state_frame t) ev rec);rewrite Exit;apply(Final last).
+ exact Keep.
+ transitivity(spendable v ev);[exact J|].
change(spendable(state_frame v)ev<=spendable h ev);rewrite <-Same.
exact(access_start_credit h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End Qz326e.

Module Qz326f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz283e Qz2851 Qz27e2 Qz27e1 Qz2231 Qz2830 Qz2834 Qz283d Qz3 Qz188a Qzfb0 Qzde Qz480 Qz127b Qz23 Qze0 Qz18 Qz2ac Qz5d5 Qz630 Qz81 Qz54 Qz326c Qz326e Qze3 Qz5 Qz1e Qz3c3 Qzf9 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_meter_outcome input ctxt s0 k sys lower (s h:S) op t ret ev rec:
let f0:=opcode_decl op in let body:=function_body f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->(op=244 \/op=250) ->
state_frame h=state_frame s ->evaluate(body,h)=(ret,t) ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_pricing_writes h f0 ev rec ->len_aligned s ev ->
match ret with
| Some(panSem.Return _) =>launch_result s t ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->launch_fault s t ev rec
| _ =>True
end.
Proof.
intros f0 body D start main Sys Hit U P Time Op H Run Buf Arena Mx Fr Gap St W Len.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Price:forall x,caller_path request_mark (request_site(reserve_tail body)) x body h ->
access_view s ev rec x /\spendable x ev+2<=spendable s ev).
{ intros x Path.
destruct(light_priced_request s h op ev rec x Op H Buf Arena Mx Fr Gap St W Len Path)as(View & Fee).
split;[exact View|lia]. }
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- refine(quiet_ready_return start s h t op ev rec value Op M (reached_trans _ _ _ _ _ _ Sys Hit) Fr Gap Run Price _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Reach.
pose proof(generic_arenas input ctxt s0 k lower en D U P Reach (N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ At)))as Ga.
destruct(generic_start_endowment s en mid ev rec gas (proj1(path_mapped _ _ _ _ M Reach)) Fr Gap Ga Stack Obs Align Arg Credit Body)
as(u & fin & rv & m & fp & bank & Site & Child & Same & Cm & Kind & Keys & Ev & Cur & Sp & Fp & Floor & Fits & Below & Gas & Bank & Transfer & _ & _ & _ & Seen & Al & Paid).
change(launch_result s (state_frame mid) ev rec);rewrite Same.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(reached_trans _ _ _ _ _ _ Sys R)as Ru.
pose proof(child_arenas input ctxt s0 k lower u D U P Ru (N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ R)))as Gu.
exact(child_debit input ctxt s0 k s u fin rv ev rec m fp bank gas D M Fr Gap Gu Ru Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank (or_introl (Transfer Quiet)) Seen Al Paid).
- intros ->.
refine(quiet_ready_throw start s h t op ev rec err Op M (reached_trans _ _ _ _ _ _ Sys Hit) Fr Gap Run Price _ _).
+ intros en Site.
pose proof(reached_trans _ _ _ _ _ _ Hit Site)as R.
exact(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys R)
(N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ R))).
+ exact(light_priced_early s h op ev rec t err Op H Buf Arena Mx Fr Gap St W Len).
Qed.
End Qz326f.

Module Qz3270.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2098 Qz2093 Qz20b0 Qz20c4 Qz2092 Qz20a1 Qz20c7 Qz20cb Qz1f4d Qz8b7 Qzd4 Qz1c1f Qz1893 Qz189e Qz188a Qz44f Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qz1b0 Qz8c Qz3d1 Qz8b1 Qz1305 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz1374 Qz2e5 Qz2c Qz2ac Qz5d5 Qz10 Qz1afa Qz81 Qz54 Qz55 Qze3 Qz3d0 Qz5 Qz1e Qzc Qz3c3 Qz63.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.


Import Qz3 Qz127b.

Import Qz20cc Qz27e5 Qz20d5 Qz27dd Qz229a Qz21bc Qz21be Qz1ebf Qz1aac Qz133e Qz129f.

Import Qz15af Qz15ac Qz3265 Qz3268 Qz3061 Qz234d Qz248c Qz2fac Qz2faa Qz2fa5 Qz234c Qzf0d Qz248f Qz133c Qz1bf4.

Import Qz326b Qz326d Qz326f Qz27e3 Qz27e1 Qz27e2 Qz207c Qz2e95.
Definition history_value_pending (s t:state 64 HostMemory.HostMemory) j:=
cleanup_step s t j \/ (~cleanup_step s t j /\exists pc(b:word 8),
eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
~early_dispatch_exit s b /\ ~short_stack_at s b /\
List.In(w2n b)[240;241;242;245]).

Theorem history_quiet_debits input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first (Inv:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
let Active:=payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Inv in
history_pending_edges start head lower Inv Active history_value_pending ->
history_pending_edges start head lower Inv Active history_launch_pending.
Proof.
intros D start main M Sys Path TimeSys U P Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=244 \/w2n b=250))as[Kind|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Prefix))as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
refine(activation_meter_event start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch In _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
destruct(proj2(proj2(proj2 Heads)) Prefix Lx en Frame)as(T & _ & _ & _ & (child & cur & aa & ak & Fr & Small & Gap & St & L) & Core & _).
pose proof(handles_from_core _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
assert(Ex:executing_stack_state en ev rec)by(change(executing_stack_state(state_frame en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(proj2 L)as((fl & Rows) & Child).
destruct(warm_links_from_rows en fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Caller Ix)as Layout.
assert(Buf:placed_frame_buffer en ev)by(change(placed_frame_buffer(state_frame en)ev);now rewrite Frame).
assert(Ga:guest_arenas en)by(change(guest_arenas(state_frame en));now rewrite Frame).
pose proof(quiet_pricing_writes input ctxt s0 k lower en u (w2n b) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Caller Call ltac:(lia) Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H)as Writers.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit (while_body_run _ _ _ w G Pos Tick)) Inside)as Disp.
exact(quiet_meter_outcome input ctxt s0 k sys lower en h (w2n b) z r ev rec D Sys
(reached_trans _ _ _ _ _ _ Disp Hit) U P TimeSys Kind H Body Buf Ga (path_mapped _ _ _ _ M Caller) Fr Gap Ex Writers
ltac:(change(len_aligned(state_frame en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qz3270.

Module Qz3271.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz4f5 Qz2824 Qz1bf4 Qz2821 Qz24c2 Qz286f Qz2870 Qz2857 Qz2858 Qzfd3 Qz1b56 Qz1af7 Qzd4 Qz3 Qzfb0 Qz4a Qzde Qz2c8 Qzfc Qz11ff Qz473 Qz1c19 Qz1b51 Qz1c29 Qz1bee Qze0 Qz1b27 Qz18 Qz872 Qze89 Qz2ac Qz47a Qz498 Qze1 Qz31e Qz81 Qz55 Qz5 Qz3b9 Qz3c3 Qz49a Qzf9 Qz173 Qz68.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Pricing only needs the active frame and a frame rule above the continuation. *)
Definition light_value_writes (h:S) f0 ev rec :=
forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->
rjbL x ev rec x ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
rjbL x ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.

Section Pricing.
Context (s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:light_value_writes h f0 ev rec.

Local Definition running (limit:N)(y:S):=access_view s ev rec y /\spendable y ev<=limit.
Local Lemma moved limit y z:memory_globals z=memory_globals y ->running limit y ->running limit z.
Proof.
intros E (V & Y);split;[exact(access_view_data s y z ev rec E V)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.

Local Lemma price_step limit f:value_middle f=true ->
forall site y args b ls rt z val,calls_here site f args ->
reached(before_mark funds_mark(function_body f0))h site y ->running limit y ->
Qz81.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At (V & Y) Enter Body.
apply existsb_exists in Name as(g & InG & Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank & Bf & Ga) & Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
split.
+ split.
* split;[exact(banked_stack_invocation _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(buffer_arenas_stack_invocation _ h ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here y b ls rt _ z At
(conj Sx(conj Bf Ga))Enter Body Good)).
* exact(proj2(aligned_writer _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At (conj Sx Len) Enter Body Good)).
+ pose proof (charge_credit_call ev _ h M Fr y args b ls rt z val Enter
(reached_child _ _ _ _ _ _ At (site_child _ _ _ _ _ _ _ Here Enter)) Body)as Down.
exact(N.le_trans _ _ _ (proj2(Down (proj1(proj1 Sx))))Y).
- destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
{ assert(Good:finish_or_error (Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1 Sx))as Ev.
split.
- split.
+ exact(charge_inv_light _ h s ev rec site args M Fr Gap Here y b ls rt _ z At (conj Bank(conj Bf Ga)) Enter Body Good).
+ refine(len_aligned_keep y z ev Len _).
destruct Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 My)Qz1c19.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K' & Fw).
unfold gas_cell;apply(slot3_body_keep (set_locals ls(dec_clock y)) z ev _ _ _ (proj1 My) Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
- exact(N.le_trans _ _ _ (state_fee_meter y z ev _ args b ls rt _ My Fr Ev (or_intror eq_refl) Enter Body Good) Y). }
destruct(Writers site g args y b ls rt val z ltac:(intuition congruence) Here At
(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)) Enter Body)as(((Sz & _) & Bz) & Keep).
assert(High:forall i,i<=192 ->memory z (ev+n2w i)%w=memory y (ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite frame_slot_offset;[lia|].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,cell_nat,gas_cell;rewrite !High by lia;exact Y].
split;[|exact(len_aligned_keep y z ev Len (High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i & Small & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Lemma value_request_budget target x u p:
reached(before_mark funds_mark(function_body f0))h p x ->
caller_path request_mark target u p x ->value_prefix request_mark value_middle p=true ->
access_view s ev rec x ->access_view s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(value_prefix_sound (running(spendable x ev)) _ _ _ _ _ _ _ _ _ _ Walk Check Visit (conj Seed (N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal (@memory_globals _)E)).
- exact(price_step _).
Qed.

Lemma value_fault_light err x u p:
reached(before_mark funds_mark(function_body f0))h p x ->
evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix (evm_free evm_quiet_fn) value_names p=true ->
access_view s ev rec x ->access_view s ev rec u /\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,memory_globals z=memory_globals y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)
by(intros y z E _ _;exact(moved _ y z E)).
refine(prefix_value_fault I _ _ _ value_names _ _ (proj1 M) (evm_free evm_quiet_fn) (fun _ A=>A) p Check x u err Visit Walk
(conj Seed (N.le_refl _))).
- intros y z E;exact(moved _ y z (f_equal (@memory_globals _)E)).
- intros f Name.
unfold value_names in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+ exact(price_step _ f Name).
+ intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qz4f5.arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z (charge_exception_unchanged (set_locals ls(dec_clock y)) z _ _ Cy Body) D B Iy).
+ destruct(classic(f=strlit "charge_state_gas"))as[->|OtherState].
* pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ Cy Enter Qz1c19.charge_lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Transfer y z (state_charge_exception_unchanged (set_locals ls(dec_clock y)) z _ Cy Body) D B Iy).
* exfalso;exact(evm_free_sound(b,set_locals ls(dec_clock y))Cy(quiet_callee y f args b ls rt Cy Enter(value_quiet f Name Other OtherState))_ _ Body val eq_refl).
Qed.
End Pricing.
End Qz3271.

Module Qz3272.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2835 Qz2823 Qz2824 Qz27e2 Qz2243 Qz21bb Qz2828 Qz222b Qz2238 Qz1f39 Qz2871 Qz286f Qz2858 Qz285e Qz8b7 Qz1b56 Qzd7f Qz1ac0 Qz3 Qz188a Qzfb0 Qzde Qzfc Qz8b1 Qz480 Qz127b Qzd52 Qz1b51 Qzf45 Qze0 Qz18 Qze89 Qze6a Qz81 Qz54 Qz55 Qz5 Qz3c3 Qz176 Qz1b4c Qz63.
Import Qz3271.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma light_value_early (s h:S) op ev rec t err:
let f0:=opcode_decl op in let body:=function_body f0 in let pre:=before_mark funds_mark body in
(op=241 \/op=242) ->state_frame h=state_frame s ->

placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
len_aligned s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->launch_fault s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).

assert(Start:access_view s ev rec h).
{ apply(access_view_data s s h ev rec (f_equal (@memory_globals _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,access_view s ev rec z ->spendable z ev<=spendable h ev ->launch_fault s z ev rec).
{ intros z (((((Ez & Cz & Em & _) & _) & Obs) & _) & Al) Pay.
change(spendable z ev<=spendable(state_frame h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target pricing_mark [] pre=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ h) Run)as[Early|(v & last & Init & Site & Body)].
- apply(Final t).
+ assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(value_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+ exact(checked_access_credit h t _ ev _ (value_start_check f0 Kind) Mh Fr E Early eq_refl).
- destruct(caller_path_exit_frame _ _ _ _ _ Init _ _ Body)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(access_cut_frame _ _ _ _ _ Init)as(y & Eval & Same).
assert(V:access_view s ev rec v).
{ apply(access_view_data s y v ev rec (f_equal (@memory_globals _)(eq_sym Same))).
assert(Check:checked_extra_effects launch_store(effect_function access_bnd 5)(value_start f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(access_view_keep _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I). }
destruct(value_fault_light s h f0 ev rec Mh Fr Gap Writers err v last _
Site Body (value_fault_check f0 Kind) V)as(Keep & J).
change(launch_fault s (state_frame t) ev rec);rewrite Exit;apply(Final last Keep).
transitivity(spendable v ev);[exact J|].
change(spendable(state_frame v)ev<=spendable h ev);rewrite <-Same.
exact(checked_access_credit h y _ ev _ (value_start_check f0 Kind) Mh Fr E Eval Logic.I).
Qed.
End Qz3272.

Module Qz3273.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2823 Qz2824 Qz23a2 Qz2820 Qz2420 Qz281b Qz285c Qz285f Qz2857 Qz2858 Qz285d Qz2859 Qz285e Qz285b Qz2e9 Qz1b56 Qzea Qzd4 Qz3 Qz188a Qzfb0 Qzde Qzfa Qzfc Qz8b1 Qz480 Qz127b Qze0 Qz18 Qz2ac Qz81 Qz54 Qz55 Qz3271 Qz177 Qze3 Qz5 Qz3b9 Qz3c3 Qz176 Qzf9 Qz1941 Qz63.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem light_value_budget (s:S) (site h:S) op ev rec target:
let body:=function_body(opcode_decl op) in
(op=241 \/op=242) ->frame_record ev ->caller_path funds_mark target site body h ->
state_frame h=state_frame s ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->len_aligned s ev ->
light_value_writes h (opcode_decl op) ev rec ->
exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(call_value a b c d) /\
eval site forwarded_field=Some(ValWord gas) /\
caller_path funds_mark target site (after_reserve body) rest /\
reached body h (after_reserve body) rest /\active_child rest ev /\
spendable rest ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Gap St Len Writers.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
assert(E:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 St))).
set(pre:=before_mark funds_mark body).
set(region:=paid_access_region (op=?242)(after_access body)).
assert(Cut:prefix_target (fun p=>funds_mark p ||access_mark p) [] body=Some region)
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut eq_refl)as(entry & Early & Rest).
pose proof(cut_path_reaches _ _ _ _ _ Early)as R.
pose proof(funds_access_path _ _ _ _ Early Cut eq_refl)as Access.
assert(Form:before_mark funds_mark region=paid_access_region (op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in Access.
destruct(value_bound h entry op _ Kind Access)as(a & b & c & d & Val).
assert(Ready:active_child entry ev /\spendable entry ev<=spendable h ev /\
((op=?242)=false ->transfer_test entry a b c d)).
{ destruct Kind as[->| ->].
- destruct(call_prior_test h entry ev _ a b c d Mh Fr E Val Access)as(A & L & T);auto.
- destruct(operands_before _ _ _ _ _ _ Mh Fr E Access eq_refl)as(A & L).
split;[exact A|split;[exact L|discriminate]]. }
destruct Ready as(Act & Initial & Prior).
pose proof(path_mapped _ _ _ _ Mh R)as M.
rename R into ToEntry.
clear Cut Early Form.
assert(Cut:prefix_target (fun p=>funds_mark p || request_mark p) [] region=Some(value_request(reserve_tail body)))
by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Rest Cut eq_refl)as(x & Early & After).
pose proof(funds_request_path _ _ _ _ Early Cut eq_refl)as P.
assert(Form:before_mark funds_mark region=paid_access_region (op=?242)(after_access pre))
by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in P.
assert(B:prefix_target (fun p=>request_mark p || pricing_mark p) [] (paid_access_region (op=?242)(after_access pre))=Some(after_access pre))
by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:request_mark (after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Hit:pricing_mark (after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ P B Off)as(v & R & Middle).
pose proof(value_price_debit _ _ _ _ _ _ _ _ _ M Fr Act Val Prior Hit R)as Fee.
assert(Check:value_prefix request_mark value_middle (after_access pre)=true)
by(unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity).
assert(Price:caller_path pricing_mark (after_access pre) v pre h).
{ refine(join_before_stop _ _ _ _ _ _ _ _ Access _ eq_refl R).
unfold pre,body;destruct Kind as[->| ->];reflexivity. }
assert(V:access_view s ev rec v).
{ destruct(before_mark_state _ _ _ _ _ Price)as(z & Exec & Eq).
apply(access_view_data s z v ev rec (eq_sym Eq)).
refine(access_view_keep _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity.
- refine(access_view_data s s h ev rec (f_equal (@memory_globals _) H) _).
exact(conj(conj(conj St(fun _ _=>eq_refl))(conj Buf Arena))Len). }
destruct(value_request_budget s h (opcode_decl op) ev rec Mh Fr Gap Writers _ v x _
(cut_path_reaches _ _ _ _ _ Price) Middle Check V)as(L & Less).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Ex.
assert(Stable:preserves_to request_mark(strlit "value")region=true)
by(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity).
pose proof(path_local _ _ _ _ _ _ Early Stable)as Value.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(value_request_path _ _ _ _ (proj1 Mx) After)as(u & request & Walk & Step & Req & Keep & Same).
rewrite Value,Val in Keep.
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Same:globals u=globals x);exact Ex).
destruct(value_reservation_at_site u site op ev request _ target Kind Keep (path_mapped _ _ _ _ Mx Step) Fr Eu Req Walk)
as(gas & rest & Field & More & Rr & Er & Debit).
exists a,b,c,d,gas,rest;split.
{ rewrite(path_local _ _ _ _ _ (strlit "value") Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val. }
refine(conj Field(conj More(conj(reached_trans _ _ _ _ _ _ ToEntry(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Step Rr)))(conj Er _)))).
change(spendable entry ev<=spendable(state_frame h)ev)in Initial;rewrite H in Initial.
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
eapply N.le_trans;[|exact Initial]. clear -Debit Eq Less Fee. lia.
Qed.
End Qz3273.

Module Qz3274.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.

Import Qz4f5 Qz2824 Qz223b Qz23a5 Qz2240 Qz23a4 Qz2e9 Qz15ea Qz1b56 Qzd4 Qz3 Qzde Qz50 Qz8c Qz8b1 Qz480 Qze0 Qz18 Qz2ac Qz31e Qz81 Qzf7 Qze3 Qz5 Qz3b9 Qz3c3 Qz68.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Lemma reservoir_access_credit {F} target (o:state 64 F) (u next:state 64 F) q ev (rec:word 64):
mapped next ->frame_record ev ->w2n rec+104<=w2n ev ->active_child next ev ->access_view o ev rec next ->
caller_path funds_mark target u
(Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next ->
exists x,reached (Dec(strlit "reservoir")One(gas_load(strlit "ev")72)(Seq reservoir_zero q))next q x /\
caller_path funds_mark target u q x /\access_view o ev rec x /\spendable x ev=spendable next ev.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _ (Seq _ _) _ |- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(reservoir_zero,?st)=(None,?last) |- _=>
exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];
split;[refine(access_view_keep reservoir_zero st last o ev rec None _ _ Fr Gap View E Logic.I);
[vm_compute;reflexivity|exact Mnext]| destruct(stored_word _ _ _ _ _ _ (gas_address_eval st _ ev 72 Ev)
(eq_refl:eval st (panLang.Const(n2w 0))=Some(ValWord(n2w 0))) E)as(_ & _ & Keep);
unfold spendable,cell_nat,gas_cell;rewrite !Keep by(intro Bad;apply offset_equal in Bad;change(dimword 64)with 18446744073709551616 in *;lia);reflexivity]
end.
Qed.

Definition sender_access_credit {F} op(h o:state 64 F) ev rec:Prop:=
forall site x args b ls rt val z,
caller_path sender_site site x(funds_setup op)h ->sender_site site=true ->
calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
access_view o ev rec x ->access_view o ev rec z /\spendable z ev=spendable x ev.

Lemma access_credit_to_funds {F} op(h next u o:state 64 F) ev (rec:word 64) target:
(op=241 \/op=242) ->mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
sender_access_credit op h o ev rec ->
reached(function_body(opcode_decl op))h(after_transfer_expansion op)next ->
access_view o ev rec next ->caller_path funds_mark target u (after_transfer_expansion op)next ->
access_view o ev rec u /\spendable u ev=spendable next ev.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(sender_layout op Op)as(Layout & Bind & Pure & Check & First).
rewrite Layout in R,Path.
destruct(reservoir_access_credit _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x & Site & Tail & Len & Pay).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(sender_cut_path _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(sender_head _ _ _ _ _ Tail)as(b & ls & rt & val & z & Entry & Run & After).
pose proof(Keep _ x (sender_args op) b ls rt val z Cut eq_refl (conj eq_refl eq_refl) Entry Run Len)as(Same & Debit).
destruct(before_mark_state _ _ _ _ _ After)as(y & Eval & Data).
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(reached_code _ _ _ _ At)C)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Pure (set_var(strlit "sender")val(set_locals(locals x)z)) y _ Cz Eval)as Back.
split;[exact(access_view_data o z u ev rec (eq_trans(eq_sym Data) Back) Same)|].
rewrite <-Pay,<-Debit;unfold spendable,cell_nat,gas_cell;now rewrite(f_equal fst (eq_trans(eq_sym Data) Back):memory u=memory z).
Qed.
End Qz3274.

Module Qz3275.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2823 Qz2824 Qz2820 Qz285c Qz2863 Qz2862 Qz2857 Qz2858 Qz2e9 Qz1b56 Qz3 Qz188a Qzfb0 Qzde Qzfc Qz480 Qz127b Qze0 Qz18 Qz2ac Qz239f Qz81 Qz54 Qz55 Qz3271 Qz177 Qz5 Qz176 Qzf9 Qz1941 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_view (s h:S) op ev rec rest:
let f0:=opcode_decl op in
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
len_aligned s ev ->let body:=function_body f0 in reached body h (after_reserve body) rest ->
access_view s ev rec rest.
Proof.
intros f0 Op H Buffer Arena Mh Fr Gap Stack Writers Len body R.
pose proof(expansion_path op h rest Op (proj1 Mh) R)as Exp.
assert(Cut:prefix_target (fun p=>funds_mark p ||paid_expand_mark p) [] body=Some(after_reserve body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(funds_expansion_path _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
set(pre:=before_mark funds_mark body)in *.
assert(A:prefix_target (fun p=>paid_expand_mark p ||pricing_mark p) [] pre=Some(after_access pre))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ E A ltac:(unfold pre,body,f0;destruct Op as[->| ->];reflexivity))as(v & Price & More).
assert(B:prefix_target (fun p=>paid_expand_mark p ||request_mark p) [] (after_access pre)=Some(value_request(reserve_tail pre)))
by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ More B eq_refl)as(x & Middle & EndPath).
assert(V:access_view s ev rec v).
{ destruct(before_mark_state _ _ _ _ _ Price)as(z & Exec & Eq).
apply(access_view_data s z v ev rec (eq_sym Eq)).
refine(access_view_keep _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- refine(access_view_data s s h ev rec (f_equal (@memory_globals _) H) _).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Check:value_prefix request_mark value_middle (after_access pre)=true)
by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(value_request_budget s h f0 ev rec Mh Fr Gap Writers _ v x _
(cut_path_reaches _ _ _ _ _ Price) Middle Check V)as(Vx & _).
pose proof(path_mapped _ _ _ _ Mh (cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv (cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(before_mark_state _ _ _ _ _ EndPath)as(y & Eval & Same).
apply(access_view_data s y rest ev rec (eq_sym Same)).
refine(access_view_keep _ x y s ev rec None _ Mx Fr Gap Vx Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
End Qz3275.

Module Qz3276.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz282c Qz223b Qz281b Qz23a4 Qz2863 Qz1b56 Qzea Qz1623 Qzd4 Qz3 Qz188a Qzfb0 Qz4a Qzde Qzfa Qz480 Qz127b Qzfa1 Qz281d Qz7 Qze0 Qz18 Qz2ac Qz31e Qz81 Qz54 Qz3166 Qz3271 Qz3273 Qz3274 Qz3275 Qz177 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_funds (s h start:S) op ev rec site target:
let f0:=opcode_decl op in let body:=function_body f0 in
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped start ->reached Qz1e.entry_call start body h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
(forall x node args,calls_here node (strlit "get_account") args ->
above_continuation (funds_setup op) h x ev rec node (strlit "get_account") args) ->
len_aligned s ev ->caller_path funds_mark target site body h ->
access_view s ev rec site /\
exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(call_value a b c d) /\
eval site forwarded_field=Some(ValWord gas) /\
spendable site ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev.
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
destruct(light_value_budget s site h op ev rec target Op Fr Path H Buffer Arena Ms Gap Stack Len Writers)
as(a & b & c & d & gas & rest & Val & Field & Walk & R & Er & Budget).
pose proof(light_value_view s h op ev rec rest Op H Buffer Arena Mh Fr Gap Stack Writers Len R)as View.
assert(Shape:after_reserve body=Seq(discard "extend_memory"[quote_arg])(value_expanded body))
by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h (after_reserve body)rest)in R.
change(caller_path funds_mark target site (after_reserve body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(caller_path_seq_inv _ _ _ _ _ _ Walk eq_refl)as(z & Call & Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(expansion_view start rest z s ev rec _ M0 (reached_trans _ _ _ _ _ _ Hit Rc)
Fr Gap View Call)as(_ & Vz & Down).
assert(Sh:value_expanded body=after_transfer_expansion op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
enough(sender_access_credit op h s ev rec)as Sender.
{ destruct(access_credit_to_funds op h z site s ev rec target Op Mh Fr Gap Sender At Vz Next)as(V & Same).
split;[exact V|exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]]].
rewrite Same;clear -Budget Down;lia. }
intros node x args p ls rt val fin Visit Mark Here Enter Run (((St & Obs) & B & A) & L).
destruct(Getter x node args Here x p ls rt _ fin (cut_path_reaches _ _ _ _ _ Visit)
(conj(conj St(fun _ _=>eq_refl))(conj B A)) Enter Run Logic.I)as(((Sf & _) & Bf & Ga) & Keep).
split.
2:{ unfold spendable,cell_nat,gas_cell.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
refine(conj(conj(conj Sf _)(conj Bf Ga))(len_aligned_keep x fin ev L _)).
- intros q I;rewrite <- (Obs q I);apply Keep.
destruct I as([(off & Low & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz3276.

Module Qz3277.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2824 Qz223b Qz27e2 Qz27e1 Qz1f3c Qz281b Qz2869 Qz286d Qz1b56 Qzea Qzd7f Qzd4 Qz3 Qz1 Qz188a Qzfb0 Qzde Qzfa Qzfc Qz480 Qz127b Qz1c1b Qz1bec Qz1bed Qze0 Qz18 Qz2ac Qz31e Qz81 Qz54 Qz55 Qz3166 Qz3271 Qz3272 Qz3276 Qz5 Qz1e Qz3b9 Qz3c3 Qz86c Qz1b4c Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_outcome (s h start:S) op ev rec t r:
let f0:=opcode_decl op in let body:=function_body f0 in
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->mapped start ->reached Qz1e.entry_call start body h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
(forall x node args,calls_here node (strlit "get_account") args ->
above_continuation (funds_setup op) h x ev rec node (strlit "get_account") args) ->
len_aligned s ev ->
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit s t ev rec r \/
exists u target a b c d gas en mid,
caller_path funds_mark target u body h /\
FLOOKUP(locals u)(strlit "value")=Some(call_value a b c d) /\
eval u forwarded_field=Some(ValWord gas) /\
reached body h begin_generic en /\memory_globals en=memory_globals u /\
paid_addresses u en /\has_word en(strlit "gas")gas /\access_view s ev rec en /\
spendable en ev+w2n gas+100+value_premium(call_value a b c d)<=spendable s ev /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
state_frame t=state_frame mid /\(exists v,r=Some(panSem.Return v)).
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Run Flow.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target funds_mark [] body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists call_target;exact(proj1 call_cut)|exists cc_target;exact(proj1 cc_cut)]. }
destruct C as(target & Cut).
assert(Split:(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark funds_mark body,h)=(r,t)) \/
exists u last,caller_path funds_mark target u body h /\reached body h target u /\evaluate(target,u)=(r,last)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;exists ex;auto|now right]. }
destruct Split as[(ex & -> & Early)|(u & last & Path & Site & Bind)].
{ left;assert(Ms:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
exact(light_value_early s h op ev rec t ex Op H Buffer Arena Ms Fr Gap Stack Writers Len Early). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(light_value_funds s h start op ev rec u target Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path)
as(View & a & b & c & d & gas & Val & Field & Budget).
destruct(value_suffix s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia) Site Bind Flow)
as[Done|(en & mid & Reach & Data & Addr & Amount & V & _ & Gen & Frame & Ret)].
- left;destruct Flow as[(v & ->)|(ex & ->)].
+ change(launch_result s (state_frame t) ev rec);rewrite Exit;exact Done.
+ change(launch_fault s (state_frame t) ev rec);rewrite Exit;exact Done.
- right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj (eq_trans Exit Frame) Ret))))))))))).
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End Qz3277.

Module Qz3278.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz283e Qz2851 Qz284c Qz223b Qz27e1 Qz251e Qz283d Qz2869 Qz2e9 Qz3 Qz188a Qzfb0 Qzde Qz480 Qz127b Qz23 Qz18 Qz186f Qz2ac Qz2f2c Qz5d5 Qz630 Qz31e Qz81 Qz54 Qz3166 Qz3271 Qz3277 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_value_launch input ctxt s0 k sys lower (s h:S) op ev rec t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
light_value_writes h f0 ev rec ->
(forall x node args,calls_here node (strlit "get_account") args ->
above_continuation (funds_setup op) h x ev rec node (strlit "get_account") args) ->
Qz2f2c.paid_ready h f0 ->len_aligned s ev ->let body:=function_body f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(light_value_outcome s h start op ev rec t r Op H Buffer Arena M (reached_trans _ _ _ _ _ _ Sys Handler)
Fr Gap Stack Writers Getter Len Run Flow)
as[Done|(u & target & a & b & c & d & gas & en & mid & Path & _ & _ & Hit & Data & Addr & Arg &
(((StackEn & Obs) & _ & Ga) & Align) & Credit & Body & Frame & v & ->)];[exact Done|].
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Mg).
pose proof(handler_readable_launch_rows _ _ _ _ _ _ Exec Hit Mg (eq_trans Data(eq_sym Mg)) Addr
(Ready pre u target Exec Path Mg))as Rows.
pose proof(reached_trans _ _ _ _ _ _ Handler Hit)as At.
destruct(generic_start_endowment s en mid ev rec gas (proj1(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At)))
Fr Gap Ga StackEn Obs Align Arg ltac:(lia) Body)
as(u0 & fin & value & m & fp & bank & Site & Child & Same & Cm & Kind & Keys & Ev & Cur & Sp & Fp & Floor0 & Fits & Below & Gas & Bank & _ & Transfer & Globals & Old & Seen & Al & Paid).
pose proof(endowed_rows en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(reached_exit_clock _ _ _ _ Entry))as Bound.
pose proof(child_arenas input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn [snd] in Time.
exact(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(launch_result s (state_frame t) ev rec);rewrite Frame,Same.
exact(child_debit input ctxt s0 k s u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank
(or_intror(conj Rows0(ex_intro _ lower (conj U(conj P EndTime))))) Seen Al Paid).
Qed.
End Qz3278.

Module Qz3279.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2377 Qz22eb Qzf0c Qz3 Qz318 Qz188a Qz1a9 Qzde Qz2c8 Qz480 Qz127b Qz24f3 Qz18 Qz872 Qz2ea6 Qz5d5 Qz31e Qz81 Qz54 Qz3167 Qz3271 Qze97 Qz5 Qz1e Qz1345 Qz63.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst guest_table.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma value_writer_sites input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
light_value_writes e (opcode_decl op) ev rec.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ
site name args x b ls rt val z W Here At Ix Enter Run.
assert(Ne:name<>strlit "extend_memory")by(destruct W as[->|[->|[->| ->]]];discriminate).
assert(Wm:member_name setup_writers name=true \/name=strlit "get_account" \/op=241 /\name=strlit "is_account_alive").
{ destruct W as[->|[->|[->|Al]]];try (left;reflexivity).
right;right;split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exact(paid_record_writers x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here x b ls rt _ z At Ix Enter Run Logic.I).
Qed.
End Qz3279.

Module Qz327a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz207d Qz207e BBCopy Qz27e2 Qz27e1 Qz2517 Qz22eb Qz2869 Qz1f4d Qz1623 Qz3 Qz188a Qzfb0 Qz1a9 Qz1b9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz8c Qz8b1 Qz480 Qz127b Qz23 Qz31b Qz1310 Qz189a Qzf46 Qzf Qz18 Qz186f Qz1da Qz46f Qz2ac Qz2e7e Qz2f2c Qz248f Qz5d5 Qz10 Qz81 Qzf19 Qz54 Qz2f7a Qz3167 Qz1061 Qz3278 Qz3279 Qze3 Qz5 Qz2f7e Qz1fc6 Qz1e Qzc Qz2f0a Qz2f0b Qz2e95 Qz2eb3 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_value_dispatch input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
bb_aw_head start (lower+1) ->payment_light_sites start (lower+1) ->selected_transfer_targets start (lower+1) ->
forall head x y j,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->(lower+1)<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1e.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->
reached (function_body guestFn_process_unchecked_system_transaction)sys frame_dispatch_call a ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
len_aligned a ev ->launch_result a u ev rec.
Proof.
intros D start U P AWH (_ & _ & _ & _ & _ & _ & Lookup) GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena Disp Sys TimeSys Align.
pose proof(lookup_call_part _ _ (lookup_account_part _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
assert(High:lower+1<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head (lower+1) Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & Carry).
destruct(selected_warm_links a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:readable_target bs tx msg fence first a ev)by exact(readable_target_frame bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame(dispatch_entry a(n2w(w2n op))) ->paid_ready h(opcode_decl(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:(lower+1)<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells & Reg) & Tables & Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(readable_input_rows h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold active_child;rewrite(f_equal (@globals _ _) En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(runtime_readable_sender 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ (fun _=>Cells)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Lop as[->| ->];cbn[List.In];auto).
assert(Outcome:forall h z r,reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl(w2n op)),h)=(r,z) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
value_exit a z ev rec r).
{ intros h z r Hit H Eval Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))as Mhit.
refine(light_value_launch input ctxt s0 k sys lower a h (w2n op) ev rec z r D Sys
(reached_trans _ _ _ _ _ _ Disp Hit) U P TimeSys Lop H Pb Arena Fr Gap Ex _ _ (Ready h Hit H) Align Eval Flow).
- exact(value_writer_sites input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(paid_record_writers o input ctxt s0 k lower a u h (w2n op) ev rec bs pl rows n bo arr tx log builder msg fence first
node (strlit "get_account") args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA
(or_intror(or_introl eq_refl)) ltac:(discriminate 1) Here). }
refine(activation_credit_dispatch (w2n op) frame_dispatch_call a a u ev rec Kind (reached_root _ _)
Fa (path_mapped _ _ _ _ M Site) Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval (or_intror(ex_intro _ ex eq_refl))).
Qed.
End Qz327a.

Module Qz327b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz229a Qz2437 Qz242e Qz242c Qz242a Qz242b Qz182f Qzd54 Qz8b7 Qzf3 Qzd4 Qz3 Qz1 Qz44f Qz1a9 Qz18 Qz5d5 Qz81 Qz54 Qz2efd Qze3 Qz5 Qz670 Qz12ab Qz1e Qzfd0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Theorem history_guard_rows input ctxt s0 k d u (entry result:S) m ca o lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (function_body guestFn_start_child)entry ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log) ->
mapped entry ->Tables entry ->Key entry ca ->
has_word entry(strlit "cm")m ->has_word entry(strlit "kind")(n2w 2) ->
gas_cell entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->
create_flow o ->evaluate(function_body guestFn_start_child,entry)=(o,result) ->
exists z last,state_frame result=state_frame last /\creation_locals entry z /\creation_keys entry z /\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\
Tables z /\Key z ca /\preserves_reservations entry z bs tx msg fence first /\
(forall a,contained_word msg 176 a ->memory z a=memory entry a) /\
reached(function_body guestFn_start_child)entry create_guard z /\evaluate(create_guard,z)=(o,last).
Proof.
intros D start Site Route U P Run Time Floor J M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(creation_prelude entry result m o (proj1 M) Cm Kind Flow EntryRun)
as(z & last & _ & Cx & Init & Guard & Tail & Exit).
set(x:=set_var(strlit "csnap")(ValWord(n2w 0))entry)in *.
assert(Path:reached frame_dispatch_call d child_prelude x).
{ refine(reached_trans _ _ _ _ _ _ Route _).
rewrite start_child_exn_shape;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(Kx:has_word x(strlit "kind")(n2w 2)).
{ unfold x,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
assert(Pre:evaluate(child_prelude,x)=(None,z)).
{ rewrite evaluate_eqn;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval].
rewrite Kx;exact Init. }
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ x _ D Site Path(proj1 journal_globals_fixed))J).
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u x z
D U P Site Path Run Time M
(indexed_transfer_tables_same_data entry x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl T)
Jx Floor Cx Cell (created_key_keep entry x _ _ _ _ _ _ (preserve_reservations_frame entry x _ _ _ _ _ eq_refl)K0)
Kx Ptr Pre)as(W & Tz & Kz & Hold & Keys & Hi).
exists z,last;refine(conj Exit(conj(creation_init_locals _ _ Kind Init)(conj Keys(conj Hi(conj Tz(conj Kz(conj _ (conj W(conj Guard Tail))))))))).
exact(preserve_reservations_trans entry x z _ _ _ _ _ (preserve_reservations_frame entry x _ _ _ _ _ eq_refl)Hold).
Qed.
End Entry.
End Qz327b.

Module Qz327c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz229a Qz242d Qz2437 Qz242a Qz243f Qz24c5 Qz27e2 Qz2421 Qz22eb Qz182f Qzd54 Qz8b7 Qzd4 Qz2c5 Qz3 Qz1 Qz1893 Qz44f Qzfb0 Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz1c23 Qz8b1 Qz23 Qz1bef Qz18 Qz2ac Qz5d5 Qzf5e Qz81 Qz54 Qz327b Qze3 Qz1828 Qz5 Qz12ab Qz1e Qz3b9 Qz3c3 Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Entry.
Context (bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun (x:S) ca=>created_key x bs tx msg fence first ca).

Lemma history_creation_depth input ctxt s0 k d u lower ev rec (a entry result:S) m sp fp sender ca bank gas o r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->frame_record ev ->w2n rec+104<=w2n ev ->
reached frame_dispatch_call d (nonce_tail false) a ->
reached (nonce_tail false) a (function_body guestFn_start_child) entry ->
evaluate(function_body guestFn_start_child,entry)=(r,result) ->
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->
has_word entry(strlit "kind")(n2w 2) ->scalar_locals entry resume_args ->
has_word entry(strlit "out_start")(n2w 0) ->has_word entry(strlit "out_size")(n2w 0) ->
qbb d ev rec a ->len_aligned a ev ->spendable a ev+w2n gas+2<=spendable d ev ->
w2n sponge_frontier<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_key bs tx msg fence first a sender ->created_key a bs tx msg fence first ca ->
has_word entry(strlit "cm")m ->has_word entry(strlit "contract_address")ca ->
has_word entry(strlit "child_mark")sp ->has_word entry(strlit "child_mem_mark")fp ->
scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->
globals entry=globals a |+ (strlit "scratch_ptr",ValWord m) ->
gas_cell entry m 16=panSem.Word sender ->gas_cell entry m 32=panSem.Word ca ->
gas_cell entry m 152=gas_cell a ev 168 ->gas_cell entry m 160=gas_cell a ev 176 ->
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory entry q=memory a q) ->
gas_cell entry m 40=panSem.Word gas ->gas_cell entry m 48=panSem.Word bank ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\launch_fault d result ev rec) \/
exists z final m bank rv sender sp,
o=Some(panSem.Return(ValWord(n2w 1))) /\
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(Some(panSem.Return rv),final) /\
state_frame result=state_frame final /\Tables z /\Key z ca /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\
has_word z(strlit "child_mark")sp /\w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\gas_cell z m 32=panSem.Word ca /\
gas_cell z m 16=panSem.Word sender /\readable_key bs tx msg fence first z sender /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m /\w2n m+176<=w2n rec /\
gas_cell z m 40=panSem.Word gas /\gas_cell z m 48=panSem.Word bank /\
active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
empty_word z /\observed_equal d z ev rec /\len_aligned z ev /\
spendable z ev+w2n gas+2<=spendable d ev.
Proof.
intros D start Site U P Call Cut Fr Gap Path Next Run Outcome Kind Scalars Start Size ((St & Prior) & Buf) Len Credit
Floor J T KeyA Created Cm Ca Ms Fs Low Fits Room Cap Gl From To A B Outside Gas Bank.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Dispatch.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)). pose proof(path_mapped _ _ _ _ M0 Site)as Md.
pose proof(path_mapped _ _ _ _ Md Dispatch)as Me.
pose proof(creation_tables a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:preserves_reservations a entry bs tx msg fence first).
{ intros owns R.
refine(runtime_tables_heap_frame a entry bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(created_key_keep a entry bs tx msg fence first ca Pass Created)as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:create_flow r)by(destruct Outcome as[(_ & Ret)|(ex & -> & ->)];[now left|right;exists ex;reflexivity]).
destruct(history_guard_rows bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u entry result m ca r lower
D Site Dispatch U P Call Cut Floor (eq_trans (eq_sym(dispatch_journal input ctxt s0 k d _ a _ D Site Path(proj1 journal_globals_fixed)))J)
Me Te K Cm Kind To Ptr Rflow Run)
as(z & final & Exit & Loc & Keys & Hi & Tz & Kz & Hold & Words & Guard & Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->gas_cell z ev i=gas_cell entry ev i)by(intros;apply High;rewrite frame_slot_offset by lia;lia).
pose proof(proj1 St)as(Ev & Cur & (w & Empty) & _).
assert(Active:active_child z ev)by(unfold active_child;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:empty_word z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:observed_equal d z ev rec).
{ intros q I;assert(H:w2n rec<=w2n q).
{ destruct I as([(i & Small & ->)|Big] & _);[rewrite frame_slot_offset by lia|];lia. }
rewrite High by lia;rewrite Outside by(right;lia);exact(Prior q I). }
assert(SameCredit:forall i,i=32 \/i=64 \/i=192 ->gas_cell z ev i=gas_cell a ev i).
{ intros i I;rewrite Fields by lia;unfold gas_cell;apply Outside;right;rewrite frame_slot_offset by lia;lia. }
assert(Le:len_aligned z ev)by exact(len_aligned_keep a z ev Len(SameCredit 32 ltac:(auto))).
assert(Paid:spendable z ev+w2n gas+2<=spendable d ev)by(unfold spendable,cell_nat;rewrite !SameCredit by auto;exact Credit).
destruct(creation_depth entry z final m r (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm Rflow Tail)
as[(ex & Err & Same)|(rv & dep & Ret & Cell & Depth & Open & Body)].
- left;exists ex.
destruct Outcome as[(_ & val & V)|(_ & _ & V)];[rewrite Err in V;discriminate V|].
split;[now rewrite <-V|].
change(launch_fault d (state_frame result) ev rec);rewrite Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le (N.le_trans _ _ _ (N.le_add_r _ _) (N.le_trans _ _ _ (N.le_add_r _ _) Paid))))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One & _)|(ex & Err & V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(reached_trans _ _ _ _ _ _ Dispatch(reached_trans _ _ _ _ _ _ Guard Open))(conj Body(conj Exit(conj Tz(conj Kz _)))))).
destruct Loc as(Snap & Names).
split;[unfold has_word;rewrite Names by auto;exact Cm|].
split;[unfold has_word;rewrite Names by auto;exact Kind|].
split.
{ intros key [<-|In];[exact Snap|].
destruct(Scalars key In)as(w0 & H);exists w0;unfold has_word;rewrite Names by auto;exact H. }
split;[unfold has_word;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Start|].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Size|].
split;[unfold has_word;rewrite Names by(right;right;cbn[resume_args List.map List.In];auto 8);exact Ca|].
split;[unfold gas_cell;rewrite High;[exact To|rewrite frame_slot_offset by lia;lia]|].
split;[unfold gas_cell;rewrite High;[exact From|rewrite frame_slot_offset by lia;lia]|].
split.
{ refine(readable_key_keep entry z bs tx msg fence first sender Hold _).
exact(readable_key_keep a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold gas_cell;rewrite High;[exact Gas|rewrite frame_slot_offset by lia;lia]|].
split;[unfold gas_cell;rewrite High;[exact Bank|rewrite frame_slot_offset by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End Qz327c.

Module Qz327d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2820 Qz23f3 Qz2375 Qz2376 Qz2382 Qz287a Qz287b Qz2878 Qz2898 Qz282c Qz1f3c Qz2389 Qz281e Qz142c Qzd4 Qz1b3c Qzfb0 Qz4a Qzde Qzfc Qz281d Qz1c1d Qz1bee Qze0 Qz18 Qz31e Qz81 Qz3166 Qze3 Qz5 Qz1e Qz3b9 Qz3c3 Qz1941.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem light_creation_middle (start s h:S) ev rec:
mapped start ->reached Qz1e.entry_call start (creation_body false)h ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall o site args,calls_here site(strlit "get_account")args ->
above_continuation(creation_prefix false)h o ev rec site(strlit "get_account")args) ->
after_expansion_meter s h false ev rec.
Proof.
intros M0 At Fr Gap Getter next x Early To More View.
assert(Cut:prefix_target (fun p=>ca_mark p ||account_mark p) [] (creation_body false)=Some creation_account_node)
by reflexivity.
destruct(split_before_stop _ _ _ _ _ _ _ To Cut eq_refl)as(y & ToY & Bind).
assert(First:prefix_target (fun p=>account_mark p ||after_cost_mark p) [] (creation_body false)=Some(price_tail false))
by reflexivity.
destruct(split_before_stop _ _ _ _ _ _ _ ToY First eq_refl)as(z & ToZ & Rest).
pose proof(caller_path_deterministic _ _ _ _ _ _ ToZ Early)as ->.
destruct(caller_path_seq_inv _ _ _ _ _ _ Rest eq_refl)as(mid & Extend & DecMsg).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(expansion_view start next mid s ev rec [RField 1(Var Local(strlit "x"))] M0
(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _)) Fr Gap View Extend)as(Mm & Vm & Paid).
destruct(caller_path_dec _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v & ReadMsg & Last).
pose proof(caller_path_deterministic _ _ _ _ _ _ Last(at_mark account_mark creation_account_node (set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(reserve_binding_path ca_mark(ca_node false)x y (strlit "a")One(strlit "get_account")[from_target](ca_node false)eq_refl Bind)
as(p & ls & rt & val & out & Entry & Run & Final & _).
pose proof(caller_path_deterministic _ _ _ _ _ _ Final(at_mark ca_mark(ca_node false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(creation_getter_path _ _ _ _ ToY eq_refl eq_refl)as Pick.
assert(Ix:rjbL y ev rec y).
{ rewrite Eq;destruct Vm as(((St & _) & Bf & Ga) & _).
exact(conj(conj St(fun _ _=>eq_refl))(conj Bf Ga)). }
destruct(Getter y (before_mark create_mark creation_account_node) [from_target] (conj eq_refl eq_refl)
y p ls rt _ out (cut_path_reaches _ _ _ _ _ Pick) Ix Entry Run Logic.I)as(LiveOut & Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_ & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->gas_cell x ev i=gas_cell mid ev i).
{ intros i Bound;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qz3b9.cell_nat;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St & Obs) & Bf & Ga) & Len).
refine(conj(conj(conj _ _) _)(len_aligned_keep mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj1 LiveOut)).
- intros q W;rewrite <-(Obs q W);apply High;destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End Qz327d.

Module Qz327e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz23f3 Qz2389 Qz3ae Qz318 Qz44f Qz1a9 Qz319 Qz2db Qz3ad Qz5be Qz7c1 Qz31e Qz81 Qz3ab Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Example address_floor_checked:
check_marks [] frame_dispatch_call=true /\writes_other_heap frame_dispatch_call=true /\
excludes_site mem_init_mark after_memory_init frame_dispatch_call=true /\
List.forallb(excluded_entry ca_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma reached_address_floor {F}(d x:state 64 F) second:
code d=guest_table ->allocated_through (w2n sponge_frontier)(globals d) ->
reached frame_dispatch_call d (ca_node second)x ->
forall hp,heap_ptr_at x hp ->w2n sponge_frontier<=w2n hp.
Proof.
intros Code Alloc Site hp Ptr.
destruct address_floor_checked as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached frame_dispatch_call d q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Mark:ca_mark(ca_node second)=true)by(destruct second;reflexivity).
destruct(runtime_heap_floor frame_dispatch_call d _ Code NoReset ca_mark Table Marks Pure Alloc _ _ Site Mark)
as(h & H & Bound & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact Bound.
Qed.
End Qz327e.

Module Qz327f.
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
Import Qz2824 Qz2820 Qz23f3 Qz2375 Qz2376 Qz2897 Qz287a Qz287b Qz2898 Qz2389 Qz1649 Qz142c Qz17c Qz1893 Qz188a Qz44f Qzfb0 Qz1a9 Qzde Qz41a Qz1c1d Qze0 Qz18 Qz2ac Qz81 Qz54 Qz327e Qz3ab Qze3 Qz44e Qz5 Qz1e Qz3c3 Qz1941.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Theorem light_creation_post_charge (start s d h u next pre:S) second ev rec:
mapped start ->reached Qz1e.entry_call start(creation_body second)h ->
Scratch h ->code d=guest_table ->allocated_through (w2n sponge_frontier)(globals d) ->
reached frame_dispatch_call d (creation_body second)h ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
caller_path after_cost_mark(price_tail second)next(creation_body second)h ->
access_view s ev rec next ->
evaluate(creation_prefix second,h)=(None,pre) ->

after_expansion_meter s h second ev rec ->
observed_equal s pre ev rec /\len_aligned pre ev /\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Code Alloc Inside Fr Gap Stack Path Early View Exec Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target (fun p=>create_mark p ||ca_mark p) [] (creation_body second)=Some(ca_node second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x & To & Rest).
assert(Cut2:prefix_target (fun p=>ca_mark p ||after_cost_mark p) [] (creation_body second)=Some(price_tail second))
by(destruct second;reflexivity).
destruct(split_before_stop _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y & To2 & More).
pose proof(caller_path_deterministic _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx & Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).

{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
assert(Q:keeps_key(strlit "keccak_st")after_keccak_init(creation_body second)=true /\
keeps_key(strlit "keccak_pad")after_keccak_init(creation_body second)=true)
by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(reached_keeps_key _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(reached_keeps_key _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold keccak_scratch_layout;rewrite A,B;exact ScratchH. }

pose proof(reached_address_floor d x second Code Alloc (reached_trans _ _ _ _ _ _ Inside Site))as Low.
destruct(creation_address_view s x u second ev rec (path_mapped _ _ _ _ Mh Site) Fr Gap Vx Layout Low Rest)
as((((_ & Obs) & _) & Al) & Cost).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Normal & End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as <-.
change(observed_equal s (state_frame pre) ev rec /\len_aligned (state_frame pre) ev /\
spendable(state_frame pre) ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End Qz327f.
