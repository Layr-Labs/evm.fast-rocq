From Candidate Require Import ProofBatch0053 ProofBatch0046 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0003 ProofBatch0012 ProofBatch0038 ProofBatch0023 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0035 ProofBatch0004 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0024 ProofBatch0001 ProofBatch0033 ProofBatch0045 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0021 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0044 ProofBatch0054 ProofBatch0055 ProofBatch0061 ProofBatch0048 ProofBatch0133 ProofBatch0060 ProofBatch0043 ProofBatch0056 ProofBatch0110 ProofBatch0058 ProofBatch0078 ProofBatch0074 ProofBatch0070 ProofBatch0057 ProofBatch0112 ProofBatch0128 ProofBatch0089 ProofBatch0118 ProofBatch0071 ProofBatch0059 ProofBatch0111 ProofBatch0069 ProofBatch0068 ProofBatch0067 ProofBatch0007 ProofBatch0026 ProofBatch0010 ProofBatch0005 ProofBatch0104 ProofBatch0094 ProofBatch0095 ProofBatch0077 ProofBatch0103 ProofBatch0065 ProofBatch0064 ProofBatch0079 ProofBatch0115 ProofBatch0102 ProofBatch0066 ProofBatch0091 ProofBatch0113 ProofBatch0025 ProofBatch0073 ProofBatch0034 ProofBatch0076 ProofBatch0093 ProofBatch0114 ProofBatch0063 ProofBatch0092 ProofBatch0132 ProofBatch0080 ProofBatch0088 ProofBatch0125 ProofBatch0127 ProofBatch0084 ProofBatch0062 ProofBatch0119 ProofBatch0124 ProofBatch0075 ProofBatch0123 ProofBatch0087 ProofBatch0008 ProofBatch0031 ProofBatch0009 ProofBatch0030 ProofBatch0072 ProofBatch0027 ProofBatch0041 ProofBatch0019 ProofBatch0120 ProofBatch0131 ProofBatch0082 ProofBatch0083 ProofBatch0122 ProofBatch0081 ProofBatch0099 ProofBatch0121 ProofBatch0085 ProofBatch0097 ProofBatch0129 ProofBatch0117 ProofBatch0090 ProofBatch0130 ProofBatch0086.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz3580.
Import Qzd62.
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
Import Qz1113 Qzaea Qz5d6 Qz19b.
Import Qz9c0 Qz9bc.
Theorem active_block_lookup_installed_word input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->w2n cell+8<=w2n bs ->memory last cell=memory st cell.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Member Bound CellOld.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(memory(state_frame last)cell=memory st cell);now rewrite Eq.
- assert(MarkG:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(allocated_system_lookup_word start sys key M (declaration_base _ _ _ D) Sys Member)as(p & post & nib & _ & Nib & Nlo & Sp & _ & Post & Look & _);rewrite Bound in Look;injection Look as <-.
assert(88<=w2n cell)by(assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) (function_body guestFn_process_unchecked_system_transaction) sys after_block_read before Cs ltac:(vm_compute;reflexivity) AtW)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post));exact Nib. }
destruct Gw as(hp & old & fresh & Hp & _ & Hi & BsFit & TxFit & _).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ cell=memory before cell).
{ apply(witness_word_kept before done_ cell rv (path_code _ _ (proj1 M) _ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib cell lower rv D Root Hp Hi ltac:(lia) N Nlo Sp U P Read ltac:(lia)). }
change(memory(state_frame last)cell=memory st cell);rewrite Exit;change(memory done_ cell=memory st cell);rewrite W.
change(memory(state_frame before)cell=memory st cell);rewrite Next;change(memory fin cell=memory st cell).
rewrite(Kept (n2w 88)(w2n bs+80-88)cell);[change(memory(state_frame en)cell=memory st cell);now rewrite Entry|left;unfold withdrawal_block_regions;right;right;right;right;right;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End Qz3580.

Module Qz3581.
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
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qz1132 Qz1133 Qz1134 Qzced.
Import Qz357f Qz3580 Qz9bc.
Theorem returning_system_code_installed_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists lookup codefin cv target tx log builder,has_word sys(strlit "target")target /\memory codefin cell=memory sys cell /\reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables lookup bs pl rows n bo arr tx log builder /\after_code_constructor sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder Member Bind Small CellOld.
destruct(returning_system_lookup_earlier_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell D At U P Cut Run Base Bs Init Small CellOld)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End)as After.
assert(Gr:active_block_transaction_tables result bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt) Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qz9e5.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1(path_mapped _ _ _ _ M At)) eq_refl CodeAt)). }
assert(Gl:active_block_transaction_tables lookup bs pl rows n bo arr tx log builder).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin cell=memory sys cell).
{ rewrite(active_code_operand lookup codefin bs pl rows n bo arr tx log builder cv cell (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At CodeAt)) Gl Buf BlockOrder KeyEnd Code ltac:(lia) ltac:(lia)),(Keep cell ltac:(lia));change(memory(state_frame result)cell=memory sys cell);rewrite Final;change(memory last cell=memory sys cell).
rewrite(active_block_lookup_installed_word input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell D At Site U P G Floor Addr Low ltac:(lia) Read End Member Bind CellOld);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End Qz3581.

Module Qz3582.
Import Qzd6b Qzd67 Qzde9.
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
Import Qza12 Qz196 Qze60 Qz995 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdfe.
Import Qz1135 Qz10f1 Qz1136 Qzce4 Qz9b6.
Import Qz3581 Qz9bc.
Theorem returning_system_wrapper_installed_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper cell=memory sys cell /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld.
destruct(returning_system_code_installed_word input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell D At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(active_code_return lookup codefin bs pl rows n bo arr tx log builder cv (path_mapped _ _ _ _ Ms CodeAt) Group Buf Lo End Code)as Fin.
assert(Gr:active_block_transaction_tables ready bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(recover_relative_route _ _ _ _ (function_body guestFn_process_unchecked_system_transaction) start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M) At W)as(par & Self & Path).
pose proof(system_body_same_entry sys par (proj1 Ms) Self)as <-.
assert(Twarg:has_word wrapper(strlit "target")target)by(unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Target).
pose proof(system_message_target_binding start wrapper msg target lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep cell ltac:(lia));change(memory(state_frame ready)cell=memory sys cell);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj (conj Lo End) Floor)|].
split;[exact(frame_block_tables ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(install_message_tables ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qz3582.

Module Qz3583.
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
Import Qzd5d Qz50.
Import Qz9ec.
Import Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.

Import Qzd63 Qzd5e Qzd5c Qzc2f Qzd6c Qzc30 Qz9cc Qz6b1 Qzd62 Qzce4 Qzce6 Qzce5 Qz865 Qz869 Qz60f Qze49 Qzefd Qz67b Qz9f7 Qz39b.

Import alignment.
Import Qzd69 Qzdea Qzd64 Qzcff Qz9b5 Qz996 Qz889 Qzd61.
Import Qzc2d.



Import Qz29eb Qz9b7 Qz29ea Qzce3 Qzcfa Qze61.

Import Qzd19 Qzd0d Qzcfb Qz29ec Qzfd7 Qz29db.



Import Qze6b Qz9b6 Qze68 Qz4d1 Qz995.

Import Qz9dc Qz5f5 Qz5f4 Qz3a5.
Import Qzfec.
Import Qz112e Qz9b4 Qz10dc Qz249 Qz2a0 Qz63 Qz684 Qz8c Qz19a6.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Definition after_code:=match body with Seq _(DecCall _ _ _ _ tail)=>tail|_=>panLang.Skip end.
Local Lemma system_two_ticks {F}(en z:state 64 F)rv:
evaluate(body,en)=(Some(panSem.Return rv),z) ->clock z+2<=clock en.
Proof.
intros Run.
change(evaluate(Seq early_fresh (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]after_code),en)=(Some(panSem.Return rv),z))in Run.
destruct(returning_sequence early_fresh _ en z rv eq_refl Run)as(mid & Fresh & Rest).
pose proof(returned_discard_has_clock _ _ _ _ Fresh)as Nz.
destruct(ordinary_call_exit _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & sh & v & last & _ & _ & Call & _ & Eq).
pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock last<=clock en-1)in T.
assert(Tm:clock mid=clock last)by(rewrite Eq;reflexivity).
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Rest)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(args & p & locals0 & shape & val & result & finish & _ & _ & Code & End & ->).
pose proof(evaluate_clock _ _ _ _ Code)as Tc;change(clock result<=clock mid-1)in Tc.
pose proof(evaluate_clock _ _ _ _ End)as Te;change(clock finish<=clock result)in Te.
change(clock finish+2<=clock en);lia.
Qed.
End Qz3583.

Module Qz3584.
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
Import Qzce4 Qzcdb.
Local Definition beacon_invocation_mark(p:prog 64):=match p with
|panLang.Call _ f (Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Local Example beacon_invocation_parent:unique_route[seq_first]beacon_invocation_mark beacon_call_site beacon_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem direct_beacon_call_origin {F}(start b:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start beacon_call b ->reached Qz1d.entry_call start beacon_call_site b.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ beacon_invocation_parent C At)as(s & P & q & u & [= <-] & E & _ & <-).
rewrite(proj1 beacon_call_shape)in E.
destruct(seq_child_cases _ _ _ _ _ E)as[(_ & ->)|(Bad & _)];[exact P|discriminate Bad].
Qed.
End Qz3584.

Module Qz3585.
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
Import Qzd63.
Import Qz17d3 Qze78.
Import Qz17d4 Qz3583 Qz112e.
Theorem prepared_at_direct_beacon input ctxt s0 k b en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)en ->
clock en=clock b-1 ->lower<=clock en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists bo,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\prepared_system_entry en bo.
Proof.
intros D start Visit At Tick Cut Prior Saved.
destruct(initialized_first_system_tables input ctxt s0 k en lower D (reached_trans _ _ _ _ _ _ Visit At) Cut Prior Saved)
as(b' & first & bo & B & F & Bo & Tables & [Same|Later]).
- subst first;exists bo;auto.
- assert(b'=b)by(exact(unique_beacon_call_state start b' b (evaluate_decls_functions _ guestAst s0 D) B Visit));subst b'.
destruct Later as(v & mid & tail & Call & Frame & Ct & R & Path).
pose proof(Qz3583.system_two_ticks first mid v Call).
pose proof(path_clock_bound _ _ _ _ F);pose proof(path_clock_bound _ _ _ _ Path);lia.
Qed.
Import Qz3584.
End Qz3585.

Module Qz3586.
Import Qz1594 Qz112e.
Import Qzd6b Qzd67 Qzde9.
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
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdfe.
Import Qz46 Qzd54 Qzd5c.
Import Qzd6c Qzf17 Qz9dc Qz5f5 Qz5f6 Qz97e Qz2f0.
Import Qz357c Qz357d Qz9bc Qz1113 Qz17d3 Qz3582.

Import Qz5f7.

Import Qz9be Qzce9 Qz3585 Qz3576.
Import Qzce4 Qzcdb Qz3 Qzce6 Qz436 Qzce5 Qz2aa8 Qz17 Qz19a3 Qz60f Qz19d Qz7e Qz50 Qz10dc Qz32a3 Qz32e4 Qz3571 Qz1a3 Qz5 Qz1d Qz1f54 Qz2dd9 Qz2ddd Qz19a9 Qz1a2.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qz4da Qz4d1 Qz4d9 Qz1675 Qz1676 Qzffe Qz1000 Qz1004 Qz1001 Qz1003 Qzd86 Qz4d5 Qz4d6 Qz4b8 Qz31f.
Import Qz2a17.
(* Both writes are scoped to this particular completed beacon call. *)
Definition beacon_target_writers (start b:state 64 HostMemory.HostMemory) lower :=
forall ls rv fin,let sys:=set_locals ls(dec_clock b) in
system_call_entry beacon_args b sys ->reached Qz1d.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
forall bo key cell,FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
prepared_system_entry sys bo ->List.In key system_target_globals ->
FLOOKUP(globals sys)key=Some(ValWord cell) ->
(forall pl,has_word b(strlit "pl")pl ->w2n cell+16<=w2n pl) ->
pm_callbacks start sys lower cell /\
(forall u v,reached body sys system_incorporate_then_mark u ->
evaluate(system_incorporate_call,u)=(None,v) ->memory v cell=memory u cell).
End Qz3586.

Module Qz3587.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1113 Qzaea Qz5d6 Qz19b Qz9e3 Qzd0d Qzd19 Qz162 Qz4b Qzcfa Qz9b7 Qz2f5 ProtectedGlobal Qz1 Qz60f Qz22 Qz437 Qz50 Qz1a3 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1594 Qz112e Qzcdb Qzd46 Qz436.
Import Qz9bc Qz357d.

(* The installed slot can belong to a later call. Its name is already
   bound at the earlier system entry. *)
Theorem installed_word_floor input ctxt s0 k sys key cell p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body sys ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
reached body sys p s ->exists nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) /\
w2n nib+64<=w2n cell /\w2n sponge_frontier<=w2n cell.
Proof.
intros D start Root K Bind At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(allocated_system_lookup_word start sys key M (declaration_base _ _ _ D) Root K)
as(x & post & nib & _ & Nib & Nlo & Sp & _ & Post & Lookup & _).
rewrite Bind in Lookup;injection Lookup as <-.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body sys p s Cs ltac:(vm_compute;reflexivity) At)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post)).
exact Nib.
Qed.

Theorem installed_word_witness input ctxt s0 k sys key cell lower en last hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body sys ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached body sys after_block_read en ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n cell+8<=w2n hp ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
memory last cell=memory en cell.
Proof.
intros D start Root K Bind U P At Hp Top Room Run Time.
destruct(installed_word_floor input ctxt s0 k sys key cell _ en D Root K Bind At)
as(nib & Nib & Lo & Sp).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Site)as C.
apply(witness_word_kept en last cell rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib cell lower rv D Site Hp Top Room Nib Lo Sp U P Run Time).
Qed.
End Qz3587.

Module Qz3588.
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
Import Qz1565 Qz156a Qz1567 Qz14f7 Qz154e Qzd6a Qzd62 Qz1113 Qzd05 Qz9b6 Qz996 Qze61 Qzc2c Qz156b Qz156c Qz7 Qz436 Qz29d Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz22 Qz437 Qz147d Qzdfe Qz99a Qz9b7.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz1595 Qz1599 Qz159a Qz159d Qzd5c Qzd46 Qz67b Qzd64 Qz9ec Qz6b7 Qz162 Qz46 Qzcdb Qzd19 Qzd0d Qz9e3.
Import Qz31c.
Import Qz3587 Qz9bc Qzd63.
Theorem ext_code_keeps_installed input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
reached body sys ext_body en ->has_word sys(strlit "target")target ->has_word en(strlit "addr")target ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall name,List.In name system_target_globals ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory last cell=memory en cell.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut name Member Bind.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(installed_word_floor input ctxt s0 k sys name cell ext_body en D Root Member Bind Visit)
as(nib0 & N0 & Nlow & Sponge).
destruct Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner' & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(W:contained_word base len cell).
{ unfold contained_word,len,base;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia. }
assert(Apart:w2n cell+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n cell)by(left;lia).
refine(proj2(output_active_catalog_ext_code_regions bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv (fun st=>memory st cell=memory en cell) D Out Ext (conj Tables Cat)
Floor ltac:(lia) Low Near Addr U P (fun x y Keep Seen=>eq_trans(Keep base len cell R W Apart)Seen) eq_refl _ Run Cut)).
intros v z ret AtV (Group & _) TimeZ Witness Seen.
destruct Group as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len (or_introl R))as(_ & _ & Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
refine(eq_trans _ Seen).
exact(installed_word_witness input ctxt s0 k sys name cell lower v z h ret
D Root Member Bind U P AtW Hp High ltac:(unfold contained_word in W;lia) Witness TimeZ).
Qed.
End Qz3588.

Module Qz3589.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz1567 Qz154e Qzd6a Qzd62 Qze77 Qze8f Qz4c6 Qze7a Qzdd4 Qze7e Qz9b6 Qze5 Qz183 Qz2e4 Qz29d Qz436 Qz9ec Qzdb Qz50 Qz2a0 Qz60f Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qzd6b Qzea8 Qz157d Qz1562 Qzeb7 Qz1551 Qz46 Qz941 Qze89 Qz6de Qz4c8 Qz352 Qz2f5 Qzd77 Qzdfe Qzd64 Qz1c8 Qzd75 Qz66d Qz67b Qzd66.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz157e Qz159e Qz1599 Qzcdb Qz14f7.

Import Qz3588 Qz9bc.
Theorem dispatch_installed_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz1d.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(leaf_table_slot post msg 152 first /\message_warm_handle post child msg) /\
message_tables_owning post bs tx msg fence first owns /\
forall name,List.In name system_target_globals ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory post cell=memory s cell.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & recipient & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
rewrite TargetWord in Word;injection Word as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ target rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(base & len & Region & W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef target lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(Handles:leaf_table_slot post msg 152 first /\message_warm_handle post child msg).
{ assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
-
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
}
split;[exact Handles|split;[exact FinalTables|]].
intros keyName Member BindCell.
pose proof(message_group_block_rows ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(withdrawal_catalog_before_forget ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Before)as Scans.
pose proof(ext_code_keeps_installed input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val
D Beacon PlLocal Out Sys (reached_trans _ _ _ _ _ _ Dispatch Visit) TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia) U P Call Cut keyName Member BindCell)as Saved.
change(memory(state_frame post)cell=memory s cell);rewrite Frame;change(memory ef cell=memory s cell);rewrite Saved.
change(memory(state_frame ent)cell=memory s cell);now rewrite En,Same.
Qed.
End Qz3589.

Module Qz358a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157a Qz157c Qz1551 Qzea8 Qzdfe Qzeb8 Qz4c6.
Import Qz15a4 Qz1134 Qz156a Qz147d Qz6b7.
Import Qz1579 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qzde8 Qzde9 Qz60 Qza12.
Import Qz15a3.
Import Qz1562 Qz1577 Qz1578 Qzd6b Qzeb7 Qze90 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd6a Qz151c Qz14f2 Qz9ec Qz9b7 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz60f Qz2a0 Qz19d Qz2ff Qz1a3.
Import Qzcdb Qz15a2 Qz1595 Qzd0d Qzd19 Qz31c Qzd63 Qzd64 Qz7.
Import Qzd62.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70.
Import Qz15a5 Qz15a4 Qz15a3 Qz1134 Qzd64 Qzd63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
(* P5 (A): the owned-word lookup lemmas with the region widened to plus_tx_record, which covers (tx,72). *)
Import Qz26d2 Qz3587 Qz9bc.

Theorem installed_optional_word input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->contained_word base len a ->(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a)) ->
reached Qz1d.entry_call start output_init out ->reached output_init out opt s ->
reached Qz1d.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
refine(owned_optional_catalog_word bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv base len a Owned Word (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof Group as(h0 & os & fs & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Region)as(_ & _ & Top).
destruct Low as(name & Member & Bind).
exact(installed_word_witness input ctxt s0 k sys name a lower en last h0 v
D Sys Member Bind U P AtW Hp Hi ltac:(destruct Word;lia) End Ct'). }
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem installed_account_word input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->contained_word base len a ->(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a)) ->
reached Qz1d.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\memory z a=memory s a).
{ apply(installed_optional_word input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a
Cover CellFit BufFit KeyFit D Owned Region Word Low Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\memory mid a=memory b a ->Catalog t /\memory t a=memory s a).
{ intros [Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(state_frame t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B eq_refl)].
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
2:{ pose proof Group as(h0 & os & fs & Hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as <-.
destruct(Bounds base len Region)as(_ & _ & Limit);apply Keep;destruct Word;lia. }
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.
Theorem installed_ext_code_word input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->contained_word base len a0 ->(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a0)) ->
(w2n a0+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a0) ->
reached Qz1d.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\memory mid a0=memory s a0).
{ apply(installed_account_word input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0
Cover CellFit BufFit ltac:(lia) D Owned Region Word Low Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(output_storage_key_binding input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(active_code_region_operand_tx code_entry post bs pl rows count bo arr tx log (BuilderKeyBuffer buf) v a0
(path_mapped _ _ _ _ Mo Full) Active Sk ltac:(lia) ltac:(lia) CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Result.
change(memory(state_frame t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End Qz358a.

Module Qz358b.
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
Import Qzea1 Qzeb8 Qzea8.
Import Qzea7.
Import Qzd62 Qz2e4 Qz5e6 Qz4ab Qz15a5 Qz15a6 Qz1551 Qz1562 Qzd8a Qz4c6 Qze89 Qzebe Qzcdb Qzd63 Qze5 Qze9e Qzdb.
Import Qz358a Qz9bc.
Theorem delegated_return_installed input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:
let owns:=add_interval parent key stop in
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch dispatch_copy_rest copied ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
active_child dispatch child ->handler_frame_cells child ->frame_record child ->gas_cell dispatch child 112=Word msg ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
has_word copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
leaf_table_slot copied msg 152 first ->message_warm_handle copied child msg ->
message_tables_owning copied bs tx msg fence first owns ->withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->contained_word base len a ->
(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord a)) ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
88<=w2n a ->w2n a+8<=w2n msg ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab & Ec & Wc & Fd);rewrite(proj2 First)in Fd;injection Fd as <-.
assert(Slot:leaf_table_slot copied child 168 first)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
pose proof Group as(h & old & fresh & warm & Hp & _ & Max & BsEnd & TxEnd & GapF & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall (b:word 64) len,b=n2w 88 /\len=w2n msg-88 ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart).
{ intros b len0 [-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop parent Al Gap)]).
destruct(finished_warming_catalog_words copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _
(fun b len Own=>or_introl(Cover b len Own)) Mc Fr K Ec Slot First Group Catalog (proj1 Query)(proj2 Query) Obs Run)
as(warmed & fin & Warm & TailRun & Back & Kw & Gw & Cw & WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(reached_trans _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last0 & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(entry_state:=ex)in * end.
assert(Tm:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) entry_state)
by(exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) warmed entry_state eq_refl(conj Gw Cw))).
pose proof(installed_ext_code_word input ctxt s0 k out sys dispatch entry_state ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)base len a
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf Early Arr Order D (or_introl(Cover base len(or_introl(or_introl Region)))) (or_introl Region) Word Above Apart Out Sys Scope
(reached_trans _ _ _ _ _ _ At Entry) Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in * end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a (memory post_state a) Me Ev Cells Link _ _ post_state _ last0 (reached_trans _ _ _ _ _ _ At Resume) eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(state_frame last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep (n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz358b.

Module Qz358c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz1567 Qz154e Qzd6a Qzd62 Qze77 Qze8f Qz4c6 Qze7a Qzdd4 Qze7e Qz9b6 Qze5 Qz183 Qz2e4 Qz29d Qz436 Qz9ec Qzdb Qz50 Qz2a0 Qz60f Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qzd6b Qzea8 Qz157d Qz1562 Qzeb7 Qz1551 Qz46 Qz941 Qze89 Qz6de Qz4c8 Qz352 Qz2f5 Qzd77 Qzdfe Qzd64 Qz1c8 Qzd75 Qz66d Qz67b Qzd66.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz157e Qz159e Qz1599 Qzcdb Qz14f7.

Import Qz159f Qz15a0 Qz15a7 Qz159a Qz156a Qz147d Qzd8a Qz4ab Qz437.
Import Qz3589 Qz358b Qz9bc Qzd63.
Theorem dispatch_keeps_installed input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz1d.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
forall name,List.In name system_target_globals ->FLOOKUP(globals sys)name=Some(ValWord cell) ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n msg ->memory t cell=memory s cell.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time name Member Bind Sp Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(dispatch_installed_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns
D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)
as(post & last & val & Next & Tail & End & Msg & Code & Gr & Cat & (Slot & Wh) & Ready & Prefix).
pose proof(reached_return_time _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(state_frame t)cell=memory s cell);rewrite End;change(memory last cell=memory s cell).
rewrite <-(Prefix name Member Bind).
refine(catalog_words_through_delegation start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
(fun x=>x=cell) M (declaration_base _ _ _ D) Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia) _ cell eq_refl Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L;subst x.
pose proof Prior as((Bs & PlLow & PlEnd & _) & (index & previous_heap & key0 & j & owner & tab & _ & Key0 & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ & _).
destruct(output_storage_key_binding input ctxt s0 k out _ sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key0;injection Key0 as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(Above:88<=w2n cell)by(assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
assert(W:contained_word base len cell).
{ unfold contained_word,len,base;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Apart:w2n cell+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n cell)by(left;lia).
exact(delegated_return_installed input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len cell
Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W (ex_intro _ name(conj Member Bind)) Apart Above L Copy).
Qed.
End Qz358c.

Module Qz358d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1570 Qz1574 Qz1576 Qz157e Qz14f7 Qz154e Qzd6a Qzd62 Qze77 Qz9e0 Qz4b9 Qz4c6 Qze7a Qzebc Qzec7 Qzec6 Qz1149 Qzdb Qz2e4 Qz4ab Qz5f5 Qz3a5 Qz2a3 Qzdfe Qz29d Qz60f Qz2a0 Qz50 Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz1586 Qz1587 Qz1588 Qz158c Qzd8a Qz437 Qz1c8 Qz797 Qzd6b Qzd77 Qzd68 Qz1562 Qze9c Qz1583 Qz1551 Qz183 Qze89 Qzebb Qz6de Qz941 Qz46.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz158e Qzdc9 Qz436 Qzdfe Qz9ff.
Import Qz158f Qze5 Qz158b Qzd8a Qze01 Qz38f Qz4b.
Import Qz1590 Qz31c Qz15a8 Qz1599 Qzcdb Qz156a Qz147d Qz1595.
Import Qz358c Qz9bc.
Theorem child_installed_from_execution input ctxt s0 k b out sys lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
lower<=clock(snd(evaluate(body,sys))) ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
w2n cell+8<=w2n bs ->w2n sponge_frontier<=w2n cell ->
(exists name,List.In name system_target_globals /\FLOOKUP(globals sys)name=Some(ValWord cell)) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
memory t cell=memory s cell) ->
system_child_keeps_words sys lower bs pl rows n bo arr cell(fun a=>a=cell).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell Sp (name & Mem & Bind) U P Prepared.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
refine(system_child_catalog_words_from_dispatch input ctxt s0 k sys lower bs pl rows n bo arr cell (fun a=>a=cell)
D Root U P _ _).
{ intros s t ch A E R C a Eq;cbn in Eq;subst a;exact(Prepared s t ch A E R C). }
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(system_payload_witness_geometry input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)
as(nib & Nib & Nlow & Sponge & PlLow).
intros a Eq Low;cbn in Eq;subst a.
exact(dispatch_keeps_installed input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns
D Beacon Pl Target Tgt Prior Out (reached_trans _ _ _ _ _ _ Sys Path) Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia) ltac:(lia) Cell BufFit KeyEnd ltac:(lia)
Cover Warm Catalog Leaf U P Run Cut name Mem Bind Sp Low).
Qed.
End Qz358d.

Module Qz358e.
Import Qz31c Qz2ff Qz21ed Qz2212 Qz14f7.
Import Qz22 Qz437.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qzd68 Qzd62 Qz60f Qz29d Qz4b9 Qz2a3 Qz1 Qz1a3 Qz50 Qz5 Qz3 Qz19d Qz7e Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


(* Pair (account + storage index) version of ReturningSystemCatalogDriver. *)

(* Re-exports the transaction-record keep of the Publish step. *)
Import Qz2a3.
Import Qz1940.
Import Qzcdb.
(* Extract the pre-start journal seed from the prepared path and carry it
   through the actual frame_start.  Keep the resulting obligations local
   to the one run_frames invocation chosen by this beacon. *)
Import Qz26e8 Qz26ea Qz2a17 Qz158e Qz1143 Qz263e.
Import Qzdb Qz158f Qz9ff.
Theorem system_pm_preserved input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail actual ->has_word actual(strlit "msg")message ->
evaluate(process_child_tail,actual)=(Some(panSem.Return(ValWord frame)),final) ->
w2n cell+8<=w2n message ->system_child_keeps_words sys lower bs pl rows n bo arr cell (fun a=>a=cell) ->pm_callbacks start sys lower cell.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(returning_system_catalog_at_reserved_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& (address & PFields) & JournalName & TxP & HdMsg & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & WarmProcess & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz1d.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1d.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_tx_rollback input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns address
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C PFields Process Time)
as(after & tailfin & AFields & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock & BelowMsg).
assert(Cs:code sys=guest_table)by exact(path_code _ _ (proj1 Mo) _ _ Site).
assert(actual=after)by(eapply unique_system_preparation;[exact Cs|eapply reached_trans;[exact Here|apply child_tail_preparation_site]|exact(reached_trans _ _ _ _ _ _ Body(reached_trans _ _ _ _ _ _ TailAt(child_tail_preparation_site after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _ <-.
unfold has_word in Message,Msg;rewrite Msg in Message;injection Message as <-.
intros Low Preserve en z v Entry Eval Clock.
assert(CutTail:lower<=clock tailfin).
{ pose proof(reached_return_time _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:gas_cell after msg 24=panSem.Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(Preserve after tailfin child msg te tx log buf directory floor fence first target owns Cover
(reached_trans _ _ _ _ _ _ Body TailAt) Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env (FirstChild First) Handle Recipient Ga Wa ltac:(destruct Ca as(hp & parts & records & zones & CD & CT & CI & CF & Bound & Regions & Reads);exists hp,parts,records,zones;exact(conj CD(conj CT(conj (proj1 CI)(conj CF(conj Bound(conj Regions(proj1 Reads)))))))) cell eq_refl Low)as Keep.
assert(en=process)by exact(system_process_unique sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _ <-.
change(memory(state_frame mid)cell=memory process cell);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg cell Low)).
Qed.
End Qz358e.

Module Qz358f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz12ec Qzea6.

Import Qz1113 Qz9bc Qz357d Qz437.
Theorem beacon_target_catalog input ctxt s0 k b sys lower key addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site b ->reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
state_frame sys=state_frame b ->lower<=clock sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord addr) ->
exists bo arr pl rows n bs,has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n addr /\w2n addr+24<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs addr.
Proof.
intros D start At Sys Back Time U P Member Bind.
destruct(first_beacon_catalog input ctxt s0 k sys lower D Sys Time U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as <-.
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
destruct(allocated_system_lookup_word start sys key M (declaration_base _ _ _ D) Sys Member)
as(x & post & nib & _ & _ & _ & Above & _ & _ & Lookup & _).
rewrite Bind in Lookup;injection Lookup as <-.
destruct(installed_system_target_before_block input ctxt s0 k sys addr key D Sys Member Bind)as(b0 & B0 & High).
change(FLOOKUP(globals(state_frame sys))(strlit "bs")=Some(ValWord b0))in B0.
rewrite Back in B0;change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord b0))in B0.
rewrite B in B0;injection B0 as <-.
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(initialized_system_key_address input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key0 & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs;split;[exact Pl|split;[exact Above|split;[exact High|]]].
apply(prior_withdrawal_catalog_frame first b bo arr pl rows n bs addr (path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(gas_cell(state_frame first)pl 48=Word rows /\gas_cell(state_frame first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell addr Above ltac:(lia))(conj Buffer KeyReg)))).
Qed.
End Qz358f.

Module Qz3590.
Import Qz1a4a Qz1a49.
Import Qz2c6a Qz2691 Qz2213 Qz2c5d Qz21ed Qz2212 Qz3587 Qzea5 Qz891 Qz9e3.
Import Qz26ac Qz2640.
Import Qz26ab Qz2692 Qz25eb Qz46 Qz1654.
Import Qz2694 Qz19fe Qz1a01.
Import Qz2658 Qz1.
Import Qz268e Qz26f8 Qz19a2.
Import Qzfad.
Import Qz1f57.
Import Qz13d3.
Import Qz113c.
Import Qz197c.
Import Qz2060 Qz2016.
Import Qz1979 Qz29da.
Import Qz1a42 Qz1a33 Qz166d Qz2f5 Qz13e5 Qz13e7.
Import Qz1a45.
Import Qz2b5f.
Import Qz1a44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qzd68 Qzd77 Qzd62 Qzd8e Qz322 Qz60f Qz29d Qz5f5 Qz4b9 Qzdb Qz2a3 Qz1 Qzd8a Qz50 Qz5 Qz3 Qz7e Qz1d.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1932.
Import Qz26e1 Qz2a3 Qz322.
Import Qz194f Qz1760.
Import Qz29da Qz191e Qz1c5 Qz1bf Qz25f Qz454 Qz1971.
Import Qz5.
Import Qz1940 Qz4b9.
Import Qzcdb.
Import Qz2a37.
Import Qz1a11.
Import Qz1a01.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf0b Qz1d Qz50 Qz3 Qz7e Qz29d.
Open Scope N_scope.
Import Qzd6b Qzdb Qzd62 Qzd68 Qz1 Qz5f5 Qz146a Qz5f6 Qz1599 Qz7e.
Import alignment.
Import Qz19bb Qz18b4 Qz60f.
Import panLang.
Import Qz19bb.
Import Qz1437.
Import Qz162.

Import Qz1a40 Qz1a38 Qz1a11 Qzf0b.
(* The builder account handoff with S1-S3 carried to the storage-tail entry (P2). *)

Import Qz266e.
Import Qz26b7.
Import Qz156d Qz60f.
Import Qz1a3f.
Import list.
Import pan_commonProps.

Import Qz162.
Import Qz1552 Qzd6b.
Import Qz1 Qz3 Qz7e Qzdb.
Import Qzf0b.
Import Qzd62.
Import Base.
Import words alignment.
Import Qz3 Qz1 Qz50 Qz7e Qz162.


Import Qzd68 Qzd6b.
Import Qz1d.
Import Qz18b4 Qz146a Qzd62.
Import Qz1a11.
Import Qz2673.


Import Qz1a40 Qzf0b.
Import Qz19ae.
Import Qz1a3f Qz19bb.
Import Qz26b7 Qz26ba Qz211a.
Import Qz266e Qzdb.
Import Qz2a1a Qz191e Qz25f Qz19a2 Qz1a01 Qz1552 Qz1175.
Import Qz15e6.
Import Qz2aa8 Qz5f4 Qz5f5 Qz156d.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).


Import Qz2a0 Qz2ab9 Qz2abd.
(* The exact first system call chooses the builder input and the actual
   exit branch. In the raised arm no storage writer premise is required. *)
Import Qz1980 Qz2a1d Qz19d Qz1f54 Qzce4 Qz112b Qz2abe Qz14f7 Qz436 Qz1d Qz1a3 Qz2ff.
Import Qz22 Qz1992 Qz1911 Qz1985 Qz1a41 Qz9ff.
Import Qz2ac1 Qz437 Qz166c Qz2abc Qz26ef Qz26f1 Qz19b1 Qz889 Qz6b0 Qz46 Qz67b.
Import Qz2ac2 Qz166d Qz1a31.
Import Qz2ab4.
Import Qz2b60 Qz2b65 Qz26be Qz26bd.
Import Qz9fd Qz2baf Qz25f Qz17 Qz50.

Import Qz358d Qz358e Qz15b7 Qz1221 Qz1940 Qz4b Qz31c Qz2bb0 Qz358f Qz3586 Qz20fa Qz2c49 Qz2a18 Qz26f0 Qz2a3 Qz9bc.

Theorem installed_beacon_target_writers input ctxt s0 k beacon lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site beacon ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
beacon_target_writers start beacon lower.
Proof.
intros D start Beacon U P ls rv fin sys Entry Root Run Time bo0 key cell _ _ Member Bind Payload.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(beacon_target_catalog input ctxt s0 k beacon sys lower key cell D Beacon Root eq_refl Cut U P Member Bind)
as(bo & arr & pl & rows & n & bs & Local & Sp & High & Prior).
assert(Cell:w2n cell+8<=w2n bs)by lia.
destruct(protected_beacon_cases input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell)
as(after & tailfin & child & msg & before & mark & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address &
AF & TA & Msg & Warm & Journal & At & Child & Tail & Name & Inc & Mark & End & Clock & Target & Geo & Fit & Len & Cases).

destruct(beacon_caller_pair input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)
as(First & EntryFrame & Pair).
destruct Cases as
(launch & launched & head & endrun & ret & Visit & Call & Quiet & Active & Group & Head & Drive & E & Seed & HeadGroup & Joint & (Placed & BufHead & Place & (Aligned & RootFields) & SlotHead) & Orders & Marks & TimeH & Packets & Restore & Build).

assert(Watched:driver_input_word head bs pl bo cell).
{ destruct(installed_word_floor input ctxt s0 k sys key cell driver head D Root Member Bind
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as(nib & Ni & Gap & Frontier).
right;split;[exact(Payload pl Local)|split;[exact Cell|split;[exact Frontier|]]].
split;[exact(installed_target_workspaces input ctxt s0 k sys driver head key cell D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) Member Bind)|].
intros x X;rewrite Ni in X;injection X as <-;exact Gap. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Tb:lower<=clock beacon)by(pose proof(path_clock_bound _ _ _ _ First);lia).
destruct(block_entry_word start beacon lower M (declaration_base _ _ _ D) U P Beacon Tb)
as(pre & Rpre & ToB & BeB & _).
destruct(environment_locations_cut input ctxt s0 k lower D U P pre Rpre
ltac:(pose proof(path_clock_bound _ _ _ _ ToB);lia))as(be & hp & Be & _).
rewrite Be in BeB.
pose proof(beacon_env_room input ctxt s0 k beacon lower bo arr pl rows n bs cell be D U P Beacon Tb Prior BeB)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root)as Band.
destruct(beacon_join_from_storage_words input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell (be+n2w 32)%w rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root))as(_ & Driver & (_ & _ & _ & en & done & IncSite & Ev1 & Keep) & _).
pose proof(Driver head endrun ret (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))
Drive cell Watched)as DriveCell.
split.
- destruct(system_output_ancestor start sys sys_body (evaluate_decls_functions _ guestAst s0 D) eq_refl eq_refl Root)as(out & Out & Site).
pose proof HeadGroup as(h & _ & _ & _ & _ & _ & Hi & Tx & Fe & Fm & Mf & Top & _).
change(w2n heap_limit)with scratchStart in Hi.
apply(system_pm_preserved input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg
D Out Site U P Time Run Pair Cell At Msg Child ltac:(lia)).
pose proof(prior_withdrawal_catalog_pair_base sys bo arr pl rows n bs cell Pair)as S.
refine(child_installed_from_execution input ctxt s0 k beacon out sys lower bs pl rows n bo arr cell
D Beacon Local Out Site ltac:(rewrite Run;exact Time) S Cell Sp (ex_intro _ key(conj Member Bind)) U P _).
intros ready t frame Scope Ev Call0 Cut0.
destruct(actual_beacon_prepared_driver_words input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv ready t frame
D Beacon First EntryFrame Out Site U P Time Run S Cell Scope Ev Call0 Cut0)
as(x & y & r & SiteX & Ex & Back & _ & Words).
assert(x=head)by(exact(unique_system_driver sys x head
(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)
(reached_trans _ _ _ _ _ _ Scope SiteX)
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))).
subst x;rewrite Drive in Ex;injection Ex as _ <-.
change(memory(state_frame t)cell=memory ready cell);rewrite Back.
exact(eq_trans DriveCell(Words cell ltac:(lia))).
- intros u v Here Ev.
assert(u=before)by exact(incorporate_site_unique sys u before
(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root) Here Tail).
assert(u=en)by exact(incorporate_site_unique sys u en (path_code _ start (proj1 M) _ _ Root) Here IncSite).
subst en;rewrite Ev in Ev1;injection Ev1 as <-.
apply Keep;right;split;[specialize(Payload pl Local);lia|split;[exact Sp|]].
intros nib Nib.
destruct(installed_word_floor input ctxt s0 k sys key cell sys_body sys D Root Member Bind (reached_root _ _))
as(nib0 & Ni & Gap & _).
rewrite(initialized_system_nibble_origin input ctxt s0 k sys sys_body sys D Root (reached_root _ _))in Ni.
rewrite Nib in Ni;injection Ni as <-;exact Gap.
Qed.
End Qz3590.

Module Qz3591.
Import Qz2b8e.
Import Qz2b77 Qz15f0.
Import Qz34cd Qz1a8e Qz696 Qz183 Qz1edc Qz1444 Qz67b.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The lower bound is an assertion about just one directory at system
   entry. Transport it back through the protected outer row to cover any
   compatible earlier witness, including a different choice of peers. *)
Lemma directory_floor_prior (sys:S) bs tx arr low:
directory_floor sys bs low ->
prior_targets_via sys bs tx arr (fun q=>forall c len,instance_segments q c len ->w2n low<=w2n c).
Proof.
intros(bw & Name & Term) z h0 previous prior oldTx oldOwn Top Limit Inners Slot Dom Byte Keep q I Width Ready Hit Clear c len Seg.
destruct Top as(_ & _ & _ & _ & _ & Rows & _ & Good & _).
destruct(source_forall2_left _ _ _ Rows (Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & Ib & (_ & Field) & _).
change(gas_cell z bs 32=panSem.Word(table_address br))in Field.
rewrite Slot,Field in Name;injection Name as <-.
pose proof(Keep br(in_or_app _ _ _(or_introl Ib))(Good br Ib))as Same.
assert(Live:instance_ready sys h0 br).
{ destruct(Good br Ib)as(Base & Key & Stride & Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(table_contents_frame z sys h0 h0 _ _ _ (table_lanes br) _ Contents
(N.le_refl _) Key eq_refl Dom Byte Same). }
destruct(owned_terminal_segment_frame sys z h0 br _ _ Live Term (eq_sym Dom)
(fun b n a Sg InCell=>eq_sym(Same b n a Sg InCell)))
as(ns & nx & (_ & Nodes) & (_ & Next) & Values).
destruct Hit as(tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value).
rewrite Field in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _ (Values i _ It Leaf Value)
(reusable_segment_above_address z h0 q c len (fresh_instance_is_reusable z h0 q Ready) Seg)).
Qed.
End Qz3591.

Module Qz3592.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The caller only needs to attach the new builder to an earlier
   registry below a directory bound. Index and key-buffer ordering
   are supplied independently by the beacon archive. *)
End Qz3592.

Module Qz3593.
Import Qz162.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import Qz34ab Qz3491 Qz1edc Qz1444 Qz9fd Qzdb Qz183 Qz2b73 Qz2ba7 Qz3279 Qz1654 Qz46.
Open Scope N_scope.

(* The frontier is chosen by the actual previous merge. Every target
   selected later in the history call shares that one frontier. *)
Lemma select_prior_boundary (s sys:state 64 HostMemory.HostMemory)bs hp tx:
prior_boundary s sys bs hp ->heap_ptr_at sys tx ->w2n hp<=w2n tx ->
exists bound,history_read_seed sys (bounded_reads (heap_reads bound)) /\
forall q,block_target s bs (table_address q) ->instance_ready s hp q ->
forall c len,instance_segments q c len ->w2n bound<=w2n c.
Proof.
intros(bound & dir & (_ & bw & Slot & ns & nx & (_ & Nodes) & (_ & Next) & Values) & Low & Reads) H Le.
exists bound;split.
- refine(prior_reads_seed sys dir bound Reads _).
intros p P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;lia.
- intros q (tab & ns0 & nx0 & i & Row & (_ & Nodes0) & (_ & Next0) & It & Leaf & Value) Ready c len Seg.
rewrite Slot in Row;injection Row as <-.
rewrite Nodes in Nodes0;injection Nodes0 as <-.
rewrite Next in Next0;injection Next0 as <-.
exact(N.le_trans _ _ _ (Values i _ It Leaf Value)
(reusable_segment_above_address s hp q c len (fresh_instance_is_reusable s hp q Ready) Seg)).
Qed.
End Qz3593.

Module Qz3594.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Qzd6b Qz1a59 Qzd62 Qzd68 Qz26a7 Qz26aa Qz26ae Qz155e Qz50 Qz19b6 Qz14f3 Qz18bb Qzf0b Qz9fd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Freeze one old inner segment for the account scan. Publication changes
   the packet, but the live table group already reserves the entire packet
   and every old segment at the final driver head. *)
Theorem prior_builder_tables (x tailfin before b:S) bs pl rows n bo arr tx log buf msg fence first packet stop (extra:word 64->N->Prop) c len:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
runtime_tables_owning x bs tx msg fence first(fun p k=>owns p k \/extra p k) ->
preserves_reservations x tailfin bs tx msg fence first ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
state_frame b=state_frame before ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
extra c len ->
runtime_tables_owning b bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=len)).
Proof.
intros owns Live Pass Db Bb Keep Keys Frame Room Size Seg.
set(ext:=fun p k=>owns p k \/extra p k).
pose proof(Pass ext Live)as T.
pose proof T as(h & os & fs & ws & H & A & Max & BL & TL & MF & _).
assert(Own:ext packet (w2n stop-w2n packet))by(left;right;auto).
pose proof(publish_runtime_tables tailfin before bs tx msg fence first ext packet _ T Own
ltac:(lia) ltac:(lia) ltac:(lia) Room ltac:(pose proof(w2n_lt stop);lia)
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto))
(Keys (strlit "ts") ltac:(cbn;tauto)) Db Bb Keep)as Pub.
refine(runtime_table_restriction b bs tx msg fence first ext _ _
(preserve_reservations_frame before b bs tx msg fence first Frame ext Pub)).
intros p k [O|[-> ->]];[now left|now right].
Qed.
End Qz3594.

Module Qz3595.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz34ab Qz3497 Qz314f Qz19b1 Qz19ae Qz9ec Qz1822 Qzc2d Qz67b Qz9fd Qzdb Qz46 Qz1654.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A relocated read mark is above tx. Older segments can be recovered
   from the exact previous merge, including its reservation for arr. *)
End Qz3595.

Module Qz3596.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz993 Qz154e Qz3 Qz1edc Qz1 Qz17 Qz1736 Qz1562 Qz3498 Qz314f Qz5 Qz2a19 Qz9fd Qz9ec Qz1654 Qz162 Qz1175 Qz1444.
Import Qzd77 Qz19a2 Qz18b3 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition prior_reservation (sys:S) bs tx arr (owns:word 64->N->Prop) b len :=
owns b len \/exists q,target_clear sys bs tx arr q /\instance_segments q b len.

Theorem reserve_prior_targets (sys head:S) bs tx arr msg fence first owns:
88<=w2n bs ->account_snapshot sys head bs tx ->caller_table_links head ->
message_warm_order head msg ->message_tables_owning head bs tx msg fence first owns ->
message_tables_owning head bs tx msg fence first (prior_reservation sys bs tx arr owns).
Proof.
intros Low Snap Links (Aa & Ak)
(hp & old & fresh & warm & Ptr & Al & Max & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
pose proof(proj1(Links bs tx B T))as Floor.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R & Away);split;[exact R|].
intros b len c k [Owner|(q & Clear & Seg)] Piece;[exact(Away b len c k Owner Piece)|].
pose proof(proj1 Clear b len Seg)as(_ & _ & End).
pose proof(reusable_segment_above_address head hp r c k
(fresh_instance_is_reusable head hp r R) Piece)as Above.
apply in_app_or in I as[Peer|Hot].
+ apply in_app_or in Peer as[J|J].
* assert(Ready:forall z,List.In z old ->instance_ready head hp z).
{ intros z Z;exact(proj1(proj1 Group z(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Z)))))). }
destruct(proj2(proj2(proj2 Clear)) head Snap hp old Bl Ready r J c k b len Piece Seg)as[A|A];[now right|now left].
* destruct(forall2_in_right _ _ _ _ Tr J)as(spec & Member & (_ & Slot) & _).
pose proof(Floor spec (table_address r) Member Slot);left;lia.
+ pose proof(warm_header_after_message head msg warm W Aa Ak r Hot);left;lia.
- intros b len [Owner|(q & Clear & Seg)];[exact(Bounds b len Owner)|].
destruct(proj1 Clear b len Seg)as(L & Size & End);lia.
Qed.
End Qz3596.

Module Qz3597.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz155a Qz3a4 Qzdfd Qz155b Qz67b Qzd77 Qzd6b Qz1551 Qzd62 Qz155e ProtectedGlobal Qz2f5 Qz2a5 Qz162 Qz4b Qz1 Qz46 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz29e6 Qz1553 Qzf0b Qz1552 Qz155f.
Theorem wrapper_results_keep_runtime_catalog {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns bytes:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns packet bytes ->96<=bytes ->
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
runtime_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Cover Owned End M Out AfterMsg Tables Catalog Run.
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
split.
- refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align (conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+ refine(packet_frame_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)hp hp msg fence first owns packet bytes M Catalog Ptr Top (N.le_refl _)Tables Owned AfterMsg ltac:(lia) _ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End Qz3597.

Module Qz3598.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz155f Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzeb7 Qzd6b Qz1557 Qz1551 Qz1562 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.

Import Qz15b9 Qz3597.
Theorem ordinary_wrapper_runtime_packet_bounds {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\table_heap_frame s en packet stop /\
message_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\(let Inv:=runtime_catalog_message bs pl rows n bo arr tx log buf cell directory msg fence first floor(add_interval owns packet stop) in
Inv mid ->Inv t /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(ordinary_wrapper_result_path s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(active_catalog_older_frame_before s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Catalog Heap Top Align Span Dom Byte (fun a _=>Keep a) Keys))as Retained.
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
split;[exact Room|split;[exact Span96|]]. intros Inv Mid.
destruct(runtime_catalog_message_frame mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post Mid)as(Pt & Pc).
destruct(wrapper_results_keep_runtime_catalog post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) (w2n stop-w2n packet)(fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc & Words).
split;[exact(runtime_catalog_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj Lt Lc))|].
intros a Small;rewrite(f_equal(fun x=>memory x a)Final:memory t a=memory last a),(Words a Small).
exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qz3598.

Module Qz3599.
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
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd6b Qzd6a Qzd62 Qzd86 Qzdcb Qzdc9 Qze77 Qzdfe Qze75 Qz5f5 Qz4d1 Qz3a5 Qz2a3 Qz4d6 Qz5fa Qz4d0 Qzc2c Qz159 Qz436 Qz29d Qz60f Qz2a0 Qz50 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz22 Qz437 Qzdb Qzde9 Qz46 Qz196 Qz9ff Qz1551 Qz183.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz3598 Qz15b9.
Theorem returning_system_runtime_result_path input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\(let Inv:=runtime_catalog_message bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in
Inv mid ->Inv returned /\forall a,w2n a+8<=w2n packet ->memory returned a=memory mid a).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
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
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_runtime_packet_bounds wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) R)
as(process & mid & frame & top & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
assert(ExitFrame:state_frame fin=state_frame last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(bind_same _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End Qz3599.

Module Qz359a.
Import Qz3498 Qz1654 Qz9fd.
Import Qz327b Qz314f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3055 Qzcdb Qz29d Qzd62 Qz3 Qz1 Qz14f7 Qzce5 Qz60f Qz1573 Qz19d Qz263e Qz7e Qz10dc Qz1e18 Qz4b9 Qz1a3 Qz5 Qz1d Qz1f54 Qz3599 Qz162 Qz1143 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qzd62.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
End Qz359a.

Module Qz359b.
Import Qz3150.
Import Qzd78.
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
Import Qz6b5 Qzdb Qz2a9d Qzc30 Qz3144 Qz2ba3 Qz1a0e Qz5 Qz2a19 Qz9fd Qz2672 Qz6b0 Qz1444.
Import Qz3145 Qz314f Qz32ac Qz1654 Qz46 Qz9f7 Qzf0b Qz67b Qzd6c Qzefa Qz162 Qzc2d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Publication writes only the reserved output. Its runtime group
   separates that interval from all of the block rows. *)
Lemma publication_account_snapshot t before bs pl rows n bo arr tx log buf msg fence first packet stop:
history_source_publication t before bs pl rows n bo arr tx log buf msg fence first packet stop ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
account_snapshot t before bs tx.
Proof.
intros((h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & _ & _ & (Gr & _) & _) &
Dom & Byte & Write & _) Low Size.
pose proof(w2n_lt stop).
assert(Slots:forall i,i<=72 ->gas_cell before bs i=gas_cell t bs i).
{ intros i Bound;unfold gas_cell;apply Write.
intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Keep:forall q,List.In q os ->reusable_instance_ready t h q /\owns_kept(instance_segments q)t before).
{ intros q I.
destruct(Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(R & Apart).
split;[exact R|];intros b k a Seg Cell.
pose proof(Apart packet (w2n stop-w2n packet) b k (or_intror(conj eq_refl eq_refl))Seg)as Away.
apply Write;intros i Bound Eq;subst a.
unfold contained_word in Cell;unfold segment_apart in Away;rewrite frame_slot_offset in Cell by lia;lia. }
exact(kept_account_snapshot t before bs tx h os Dom Byte Bl Slots Keep).
Qed.
End Qz359b.

Module Qz359c.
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
Import Qz66d Qzdb Qzd8a Qz2c4 Qz67e Qz3032 Qz3031 Qz3033 Qz2d9a Qz463 Qz5 Qz67b Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_target_seed {F}(s:state 64 F) bs msg (owns:word 64->N->Prop):
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg) ->
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell s msg 32=Word ptr) ->
w2n msg+40<=scratchStart ->
owns (n2w 88:word 64)(w2n bs+80-88) ->
receipt_root_query s msg owns /\
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) /\
balance_target_owned owns s.
Proof.
intros Ptr (key & Low & High & Name) Fit Area.
assert(Query:owned_query 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a (j & J & ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold contained_word;rewrite(query_cell_address key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intros(e & r & E & R & Tag) ev rec tail (X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root (initial_frames s) e r Tag))as Eq.
injection Eq as ->.
apply target_frames_cons;split.
+ left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+ intros [|i pre] p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
End Qz359c.

Module Qz359d.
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
Import Qzcdb Qz1427 Qz13e5 Qz3 Qz2f5 Qzcda Qz13e7 Qzd5e Qzce5 Qz60f Qz19d Qz7e Qz50 Qz10dc Qz5 Qz1d Qz1f54 Qz112e.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Example directory_checks:
keeps_key(strlit "bal_accounts") after_builder_name first_system_site=true /\
keeps_key builder_key after_builder_name first_system_site=true /\
keeps_key(strlit "bal_accounts") after_builder_name body=true /\
keeps_key(builder_index_name true) after_builder_name first_system_site=true /\
forallb(Qz2f5.entry_ok(builder_index_name true)after_builder_name)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Lemma history_directory_order input ctxt s0 k beacon u sys args lower p head dir buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start beacon_call_site beacon ->
reached first_system_site beacon history_call_site u ->system_call_entry args u sys ->
reached Qz1d.entry_call start body sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached body sys p head ->
FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->w2n dir<=w2n buf /\
(forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord ix) ->
w2n dir+176<=w2n ix /\w2n ix+88<=w2n buf).
Proof.
intros D start Beacon Hist Ent Root Cut U P Path Name Buf.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Root Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & Site & Frame & _ & _ & _ & _ & _ & _ &
tab & key & hp & _ & _ & _ & _ & Key & Init).
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(next & Tab & T & _ & stor & _ & Nxt & _ & last & Stor & Len & _ & High).
assert(b=beacon)by exact(unique_beacon_call_state start b beacon C Visit Beacon);subst b.
change(FLOOKUP(globals(state_frame first))(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals(state_frame first))builder_key=Some(ValWord key))in Key.
change(FLOOKUP(globals(state_frame first))(builder_index_name true)=Some(ValWord stor))in Stor.
rewrite Frame in Tab,Key,Stor.
destruct directory_checks as(A & B & S & K & Closed).
rewrite(proj2(reached_keeps_key _ _ (proj1 accounts_key_preserved) _ _ _ _ (path_code _ _ C _ _ Root) S Path))in Name.
destruct Ent as(vs & fn & ls & rt & _ & _ & ->).
change(FLOOKUP(globals u)(strlit "bal_accounts")=Some(ValWord dir))in Name.
change(FLOOKUP(globals u)builder_key=Some(ValWord buf))in Buf.
pose proof(path_code _ _ C _ _ Beacon)as CB.
rewrite(proj2(reached_keeps_key _ _ (proj1 accounts_key_preserved) _ _ _ _ CB A Hist))in Name.
rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ CB B Hist))in Buf.
change(FLOOKUP(globals beacon)(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals beacon)builder_key=Some(ValWord key))in Key.
rewrite Name in Tab;injection Tab as <-;rewrite Buf in Key;injection Key as <-.
split;[lia|intros ix Ix].
change(FLOOKUP(globals u)(builder_index_name true)=Some(ValWord ix))in Ix.
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ CB K Hist))in Ix.
change(FLOOKUP(globals beacon)(builder_index_name true)=Some(ValWord stor))in Stor.
rewrite Ix in Stor;injection Stor as <-;lia.
Qed.
End Qz359d.

Module Qz359e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz993 Qz154e Qz3 Qz1edc Qz1 Qz17 Qz1736 Qz1562 Qz3498 Qz314f Qz5 Qz2a19 Qz9fd Qz9ec Qz1654 Qz162 Qz1175 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PriorInner.
Context (sys:S)(bs pl rows count bo arr tx log buf:word 64)(extra:word 64->N->Prop)(q:table_instance).
Local Abbreviation extended := (fun b len=>extra b len \/instance_segments q b len).

Lemma target_mark_layout (s:S):
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->
transaction_fields_after_record s tx ->
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
ordinary_mark_layout bs pl rows count bo arr tx log buf extended s.
Proof.
intros (Span & _ & _ & Block) Snap Tx (Active & Bounds & Apart).
split;[exact Active|split].
- intros hp Ptr b len [E|Seg];[exact(Bounds hp Ptr b len E)|].
pose proof Active as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Range).
destruct Active as(h & old & fresh & H & _ & _ & _ & Fit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj1(Range bs 80 (or_introl(or_introl(conj eq_refl eq_refl)))))as Low.
destruct(Span b len Seg)as(L & K & F);lia.
- intros hp old fresh Ptr Rows Fresh Group item I b len c k [E|Seg] Piece.
+ exact(Apart hp old fresh Ptr Rows Fresh Group item I b len c k E Piece).
+ apply in_app_or in I as[J|J].
* assert(Ready:forall r,List.In r old ->instance_ready s hp r)
by(intros r R;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl R))))).
destruct(Block s Snap hp old Rows Ready item J c k b len Piece Seg)as[A|A];[now right|now left].
* destruct(forall2_in_right _ _ _ _ Fresh J)as(spec & Member & (_ & Slot) & _).
pose proof(Tx spec (table_address item) Member Slot)as Low.
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror J))))as Ready.
pose proof(reusable_segment_above_address s hp item c k
(fresh_instance_is_reusable s hp item Ready) Piece)as Above.
left;pose proof(Span b len Seg);lia.
Qed.


Context (cell directory:word 64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).






End PriorInner.
End Qz359e.

Module Qz359f.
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
Import Qzdf9 Qz29d Qz154e Qz156a Qz3 Qz1 Qz436 Qz22 Qz17 Qz9e3 Qz1736 Qz186d Qz1871 Qz1870 Qz1819 Qz147d Qz1562 Qz2ff Qz60f Qz7e Qz50 Qz3498 Qz1822 Qz359e Qz314f Qzc2c Qza12 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1654 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem target_ext_code sys q input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->transaction_fields_after_record s tx ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
owns_kept(instance_segments q)s t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Clear Snap Floor Run Time.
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
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
set(wide:=fun b len=>extra b len \/instance_segments q b len).
pose proof(target_mark_layout sys bs pl rows n bo arr tx log buf extra q s Clear Snap Floor Tables)as Full.
pose proof Clear as(Span & Gap & _).
assert(Q:query_owned wide addr).
{ destruct(allocated_sender_query (high_account_regions bs pl rows n bo arr tx log buf) addr Al Fit)as(F & Covered).
split;[exact F|]. intros x X;destruct(Covered x X)as(b0 & len & R & C).
exists b0,len;exact(conj(or_introl R)C). }
destruct(ordinary_account_return input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
wide nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[[_ Hi]|[-> ->]]|Seg];try pose proof(Span b0 len Seg);split;lia) Cell Buf ltac:(lia) U P
Full
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) Q eq_refl Get TimeMid)as(Layout & Catalog & Keep).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
pose proof(reached_trans _ _ _ _ _ _ Site CodeSite)as Hit.
destruct(output_storage_key_binding input ctxt s0 k out code_body code_entry D Out Hit)as(block & NameB & KeyB).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals code_entry)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in NameB;injection NameB as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out code_body code_entry _ _ D Out Hit Bs KeyB)as Ord.
assert(Own:wide (block_key_address bs) 64)by(left;left;split;[apply active_key_region|lia]).
destruct(ordinary_code_lookup bs pl rows n bo arr tx log buf wide code_entry post v
(path_mapped _ _ _ _ Mo Hit) Layout Own KeyB ltac:(lia) ltac:(lia) CodeRun)as(_ & Words).
intros c len x Seg CellX.
change(memory(state_frame t)x=memory s x);rewrite Final.
refine(eq_trans (Words c len x (or_intror Seg) CellX _) (Keep c len x (or_intror Seg) CellX)).
destruct(Gap (block_key_address bs) (receipt_region_size (block_key_address bs) arr) c len
(conj eq_refl eq_refl) Seg);unfold receipt_region_size in *;unfold contained_word in CellX;lia.
Qed.
End Qz359f.

Module Qz35a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz66d Qz6b5 Qzd62 Qz154e Qzdb Qz3 Qz1 Qz46 Qzd64 Qz189e Qz17 Qzc30 Qz1736 Qzd63 Qzefa Qz3144 Qz3150 Qz3145 Qz314f Qzd6c Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz1444 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma admission_set_snapshot (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:reusable_instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(fresh_instance_is_reusable s hp r R)|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,query_words key(record_key_size row)a ->exists b len,combined b len /\contained_word b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. pose proof Unique as ND;rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:truncate_row s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(reusable_address_unique s hp hp item br Ready (proj1 Rb));
pose proof(proj2 Sb);change(gas_cell s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r Ready (proj1 Tr));congruence).
now subst item. }
destruct(linked_ordered_insertion s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,combined b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall q,List.In q(old++fresh) ->q<>item ->
forall b len x,instance_segments q b len ->contained_word b len x ->memory t x=memory s x).
{ intros q I NE b len x Seg C;apply(Keep b len x);[|exact C]. right;exists q;split;[|exact Seg].
rewrite ListEq,in_app_iff in I;apply in_or_app;destruct I as[I|[Eq|I]];congruence ||auto. }
assert(Ready:forall q,List.In q(old++fresh) ->reusable_instance_ready s hp q).
{ intros q I;rewrite ListEq in I;exact(proj1(proj1 Full q I)). }
assert(End:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Slots:forall i,i<=72 ->gas_cell t bs i=gas_cell s bs i).
{ intros i Low;unfold gas_cell;apply(W bs 80);[left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct in_block.
- specialize(BlockOnly eq_refl);subst row;unfold owner in Slot.
change(gas_cell s bs 72=Word tab)in Slot.
assert(SlotI:gas_cell s bs 72=Word(table_address item))by congruence.
split.
+ refine(block_snapshot_kept s t bs tx hp old fresh [] Block Tx Ready _ End _).
* now rewrite app_nil_r.
* intros b len x [(-> & ->)|[(-> & ->)|(q & I & Ne & _ & Seg)]] Cell.
-- exact(W bs 80 x (or_introl(or_introl(or_introl(conj eq_refl eq_refl))))Cell).
-- exact(W tx 72 x (or_introl(or_intror(conj eq_refl eq_refl)))Cell).
-- refine(Peer q I _ b len x Seg Cell).
intro Eq;subst q;apply Ne;change(table_address item=theWord(gas_cell s bs 72));now rewrite SlotI.
+ refine(mark_step_growth s t bs tx hp stop item (replace_arrays item a) (proj1 Live) SlotI (proj1 New) _ ltac:(lia) eq_refl Origin).
rewrite Slots by lia;exact SlotI.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(kept_account_snapshot s t bs tx hp old D B Block Slots _).
intros q I;assert(J:List.In q(old++fresh))by(apply in_or_app;auto).
split;[exact(Ready q J)|];refine(Peer q J _).
intro Eq;subst q.
unfold specs in Member.
destruct(row_binding_member _ _ _ _ _ Tx Member)as(xs & r & ys & EF & ((_ & Sl) & _)).
assert(Ir:List.In r fresh)by(rewrite EF;apply in_elt).
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r (proj1 Live)(Ready r(in_or_app _ _ _(or_intror Ir))));unfold owner in Slot;congruence).
subst r;rewrite map_app,EF,map_app in ND;cbn[map]in ND.
rewrite app_assoc in ND;apply(List.NoDup_remove_2 _ _ _ ND);apply in_or_app;left;apply in_or_app;left;apply in_map;exact I.
Qed.
End OrdinaryMarks.
End Qz35a0.

Module Qz35a1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz993 Qzdf9 Qz18a0 Qz3526 Qz66d Qz29d Qzd62 Qz154e Qz156a Qz1513 Qzdb Qz3 Qz1 Qz46 Qz22 Qz17 Qza4 Qz1736 Qz1871 Qz1870 Qz1819 Qz147d Qz2ff Qz7e Qz50 Qz35a0 Qz3150 Qz314f Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz6b0 Qz162 Qzd66 Qz889 Qz1444 Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Local Abbreviation body:=(function_body guestFn_get_code).

Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (ordinary_mark_layout bs pl rows n bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma code_mark_snapshot (s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
caller_table_links s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Le:layout en)by(change(layout(state_frame en));rewrite Entry;exact Layout).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,extra b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }

refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s en fin bs tx (account_snapshot_frame s s en bs tx Entry(account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows n bo arr tx log buf extra en fin false row (table_address item) addr (n2w 1) rv
Le (caller_table_links_frame s en Entry Links) ltac:(intro E;discriminate E) Member Se Me T K V Fit Query Body).
Qed.

Lemma scratch_account_snapshot (s t:state 64 F):
layout s ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n addr)52 ->
account_snapshot s t bs tx.
Proof.
intros((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _ & Gr & _) & _) Low Bound D B Around.
refine(kept_account_snapshot s t bs tx hp old D B Bl _ _).
- intros i J;unfold gas_cell;apply Around;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh & Away).
split;[exact(fresh_instance_is_reusable s hp r Fresh)|].
intros b len x Seg Cell;apply Around.
destruct(Away addr 64 b len (Qzdf9.active_key_region _ _ _ _ _ _ _ _ _) Seg)as[L|R];unfold contained_word in Cell;lia.
Qed.

Theorem code_lookup_snapshot (s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- exact(scratch_account_snapshot s t Layout Low Bound Dom Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(ordinary_key_scratch_layout s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(ordinary_code_mark bs pl rows n bo arr tx log buf extra u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark)as(Lm & _).
refine(account_snapshot_trans s u t bs tx (scratch_account_snapshot s u Layout Low Bound Dom Byte Around)
(account_snapshot_trans u mid t bs tx _
(scratch_account_snapshot mid t Lm Low Bound Df Bf (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))))).
apply(code_mark_snapshot u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark).
pose proof Layout as((h & _ & _ & H & _) & _).
assert(Hu:heap_ptr_at u h)by(unfold heap_ptr_at;now rewrite Gl).
refine(scratch_caller_links s u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low Bound
(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _))))) Dom Byte _ _ (fun h0 x _ _ _=>Around x) Links);now rewrite Gl.
Qed.
End Code.
Theorem admission_get_code_snapshot input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->account_snapshot s t bs tx.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(output_storage_key_binding input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
refine(code_lookup_snapshot bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) Layout _ Key ltac:(lia) ltac:(lia) Run Links).
left;split;[apply active_key_region|lia].
Qed.
End Qz35a1.

Module Qz35a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.

Local Opaque evaluate guest_table guestAst.

Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.


Import Qz1736 Qz189f Qz189c.

Import Qz1175 Qz1173 Qz1158 Qze1d.
Import Qz18a0 Qz35a0 Qz314f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Lemma snapshot_record_mark (s t:state 64 F) addr ret :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s ent fin bs tx (account_snapshot_frame s s ent bs tx En (account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L Le (fun _=>eq_refl) In SlotE Me T K V Fit Query Body).
Qed.
Lemma snapshot_transaction_mark (s t:state 64 F) addr :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
refine(account_snapshot_frame s fin t bs tx Exit
(account_snapshot_trans s ent fin bs tx (account_snapshot_frame s s ent bs tx En (account_snapshot_start s bs tx)) _)).
exact(admission_set_snapshot bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L Le (ltac:(intro E;discriminate E)) In SlotE Me T K V Fit Query Body).
Qed.
End OrdinaryMarks.
End Qz35a2.

Module Qz35a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Import Qz18a0 Qz3055 Qzd62 Qz154e Qz3 Qz2f5 Qz1 Qz436 Qz22 Qz17 Qz9e3 Qz1736 Qz17fc Qz1562 Qz1577 Qz2ff Qz60f Qz19d Qz7e Qz50 Qz35a2 Qz327b Qz314f Qz1a3 Qz5 Qz1d Qz9ec Qz189c Qzd0d Qzd19 Qzaea.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem admission_optional_snapshot input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t /\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Lyt:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
set(scan:=fun x:state 64 HostMemory.HostMemory=>withdrawal_scan_catalog x bs pl rows n bo arr tx log buf cell directory floor).
refine(owned_catalog_optional_observer extra (fun u=>Lyt u /\scan u /\caller_table_links u /\account_snapshot s u bs tx)
_ _ _ s t addr rv Ms (conj L(conj C(conj Links(account_snapshot_start s bs tx)))) Q Addr _ Run).
- intros u v Frame (Lu & Cu & W & Snap);split.
+ change(Lyt(state_frame v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(caller_table_links_frame u v Frame W)(account_snapshot_frame s u v bs tx Frame Snap)).
- intros u v key Mu (Lu & Cu & W & Snap) Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_transaction_mark bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark)
(account_snapshot_trans s u v bs tx Snap(snapshot_transaction_mark bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark))))).
- intros u v key r Mu (Lu & Cu & W & Snap) Covered K Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_record_mark bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark)
(account_snapshot_trans s u v bs tx Snap(snapshot_record_mark bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark))))).
- intros u v r Here (Lu & Cu & Live & Snap) Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
destruct(admission_witness_links input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & W).
refine(conj Lv(conj Cv(conj(W Live)(account_snapshot_trans s u v bs tx Snap _)))).
pose proof(proj1 Lu)as(hp & old & fresh & Ptr & _ & Hi & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(active_account_band u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp (proj1 Lu) Ptr
ltac:(change(2701132496<=w2n bs)in SB;lia) Dom Byte _).
intros x Low End;apply(witness_word_kept u v x r (path_code _ _ (proj1 Ms) _ _ Here));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v hp nib x lower r D (reached_trans _ _ _ _ _ _ At Here)
Ptr Hi End Nu ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
Qed.
End Qz35a3.

Module Qz35a4.
Import Qz327b Qz35a3 Qz314f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import Qz17fc Qz1557 Qzae9 Qzc2c Qzde9 Qz1471 Qz437 Qz3 Qza12 Qz2a0 Qz29d Qz60.
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz3055 Qz18a0 Qz189c.
Theorem admission_account_snapshot input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links t /\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog (F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E [W S];split;[change(Layout(state_frame v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite get_account_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl (conj LayoutS C))as(Le & Ce).
destruct(admission_optional_snapshot input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce (caller_table_links_frame s en eq_refl Links) Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved & Snap).
pose proof(caller_table_links_frame z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
caller_table_links mid /\account_snapshot b mid bs tx).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb(conj LbLinks(account_snapshot_start b bs tx))))].
assert(E:reached Qz1d.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E) Group Cb Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)as(Gm & Cm).
split;[exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top (proj1 Span) Dom Byte (fun a _ H=>Keep a H))|split;[exact Cm|]].

split.
2:{ exact(active_account_rows b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp Group Hp
ltac:(change(2701132496<=w2n bs)in SB;lia) Dom Byte (fun a _=>Keep a)). }
refine(older_caller_links b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Gm hp top Hp Top
(proj1 Span) Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold heap_ptr_at in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Keep x Hx). }
destruct Transition as(Lm & Cm & W & More);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
refine(conj Lt(conj Ct(conj(caller_table_links_frame mid t Result W)_))).
exact(account_snapshot_frame s mid t bs tx Result
(account_snapshot_trans s b mid bs tx
(account_snapshot_frame s z b bs tx eq_refl
(account_snapshot_trans s en z bs tx (account_snapshot_frame s s en bs tx eq_refl(account_snapshot_start s bs tx)) Snap)) More)).
Qed.
End Qz35a4.

Module Qz35a5.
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
Import Qzd6a Qz3056 Qz3527 Qz18a0 Qz29d Qzd62 Qz154e Qz3 Qz1 Qz436 Qz22 Qz17 Qz9e3 Qz1736 Qz1870 Qz1819 Qz2ff Qz60f Qz7e Qzc2c Qza12 Qz1a3 Qz5 Qz67b Qz1d Qz9ec Qz162 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

(* An aligned system address lies in the block prefix. The ordinary
   sender proof only needs its 24-byte region and the upper table rows. *)
Lemma history_recipient_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf addr:
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Group Low Bound.
destruct(high_account_layout s bs pl rows n bo arr tx log buf Group)as(_ & Size & Apart).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & _).
assert(Lo:88<=w2n addr)by(unfold sourceBase in Low;lia).
split;[exact Group|split].
- intros hp H b len [Owned|[-> ->]];[exact(Size hp H b len Owned)|].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr G q I b len c k [Owned|[-> ->]] Seg.
+ exact(Apart hp os fs H Bl Tr G q I b len c k Owned Seg).
+ destruct(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k
ltac:(left;do 5 right;split;reflexivity) Seg)as[L|R];change(w2n(n2w 88:word 64))with 88 in *;unfold segment_apart;lia.
Qed.

Theorem history_layout_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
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
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
destruct(admission_account_links input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[_ Hi]|[-> ->]];split;lia) Cell Buf ltac:(lia) U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (caller_table_links_frame s account_entry eq_refl Seen)
(allocated_sender_query _ addr Al Fit) eq_refl Get TimeMid)as(Layout & Catalog & Links).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
apply(caller_table_links_frame post t Final).
exact(admission_get_code_links input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out (reached_trans _ _ _ _ _ _ Site CodeSite) Cell Buf Key Arr Layout (withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog) CodeRun
(caller_table_links_frame mid code_entry eq_refl Links)).
Qed.

Theorem history_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links t.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(history_layout_ext_links input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site (history_recipient_layout s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia) ltac:(lia) Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Seen Run Time).
Qed.
End Qz35a5.

Module Qz35a6.
Import Qz35a1 Qz35a4 Qz35a5 Qz314f.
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
Import Qzd6a Qz3056 Qz3527 Qz18a0 Qz29d Qzd62 Qz154e Qz3 Qz1 Qz436 Qz22 Qz17 Qz9e3 Qz1736 Qz1870 Qz1819 Qz2ff Qz60f Qz7e Qzc2c Qza12 Qz1a3 Qz5 Qz67b Qz1d Qz9ec Qz162 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import lemmas.

Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem history_layout_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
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
set(extra:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr).
destruct(admission_account_snapshot input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out Site) Account)
Name ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(intros b0 len [[_ Hi]|[-> ->]];split;lia) Cell Buf ltac:(lia) U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (caller_table_links_frame s account_entry eq_refl Seen)
(allocated_sender_query _ addr Al Fit) eq_refl Get TimeMid)as(Layout & Catalog & Links & Snap).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
refine(account_snapshot_frame s post t bs tx Final
(account_snapshot_trans s code_entry post bs tx
(account_snapshot_frame s mid code_entry bs tx eq_refl
(account_snapshot_trans s account_entry mid bs tx
(account_snapshot_frame s s account_entry bs tx eq_refl(account_snapshot_start s bs tx)) Snap)) _)).
exact(admission_get_code_snapshot input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out (reached_trans _ _ _ _ _ _ Site CodeSite) Cell Buf Key Arr Layout (withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog) CodeRun
(caller_table_links_frame mid code_entry eq_refl Links)).
Qed.

Theorem history_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n sponge_frontier<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
caller_table_links s ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(history_layout_ext_snapshot input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site (history_recipient_layout s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia) ltac:(lia) Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Seen Run Time).
Qed.
End Qz35a6.

Module Qz35a7.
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
Import Qzd6b Qzd62 Qzeb7 Qz1736 Qz1870 Qz1819 Qzd77 Qz67b Qz162 Qz1444.
Open Scope N_scope.

(* The delegated recipient is copied to a fresh buffer. Use its reservation
   in the message group to frame both sets of rows during code lookup. *)
Lemma history_owned_recipient {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns addr:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
(exists b len,owns b len /\w2n b<=w2n addr /\w2n addr+24<=w2n b+len) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf
(sender_regions(high_account_regions bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Cover Group (b & len & Own & L & R).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Group)as G.
destruct(high_account_layout s bs pl rows n bo arr tx log buf G)as(_ & Size & Apart).
destruct Group as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Rows & _ & Bounds).
destruct(Bounds b len Own)as(Lo & _ & Hi).
split;[exact G|split].
- intros hp H c k [Owned|[-> ->]];[exact(Size hp H c k Owned)|].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr Gr q I c k x y [Owned|[-> ->]] Seg.
+ exact(Apart hp os fs H Bl Tr Gr q I c k x y Owned Seg).
+ assert(E:old=os).
{ refine(bound_instance_list_unique s h hp bs _ old os B Bl _ _);intros r J.
- exact(proj1(proj1 Rows r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl J)))))).
- exact(proj1(proj1 Gr r (in_or_app _ _ _ (or_introl J)))). }
assert(Fs:fresh=fs).
{ refine(bound_instance_list_unique s h hp tx _ fresh fs T Tr _ _);intros r J.
- exact(proj1(proj1 Rows r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror J)))))).
- exact(proj1(proj1 Gr r (in_or_app _ _ _ (or_intror J)))). }
subst os fs.
destruct(proj2(proj1 Rows q (in_or_app _ _ _ (or_introl I))) b len x y Own Seg)as[A|A];unfold segment_apart;lia.
Qed.
End Qz35a7.

Module Qz35a8.
Import HostMemory.
Import Qz359f Qz3498 Qz1654 Qz9fd Qz327d.
Import Qz314f Qz35a6.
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
Import Qzd6b Qz18a0 Qz29d Qzd62 Qz3 Qz1 Qze83 Qzea1 Qzd68 Qz436 Qz22 Qz17 Qzdfe Qz146f Qz1562 Qz2ff Qz60f Qz4c6 Qze95 Qz7e Qz9ff Qz50 Qz35a5 Qz35a7 Qz1a3 Qz5 Qz1d Qz903 Qz9ec Qz157d Qz189c Qz1551.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

Definition target_step (sys s t:state 64 HostMemory.HostMemory) bs tx arr :=
account_snapshot s t bs tx /\
(account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->owns_kept(instance_segments q)s t).

Lemma target_step_trans sys s u t bs tx arr:
target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros (A & L)(B & R);split;[exact(account_snapshot_trans s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R (account_snapshot_trans sys s u bs tx Seed A) q Clear b len x Seg Cell)
(L Seed q Clear b len x Seg Cell)).
Qed.

Lemma target_step_frame sys s u t bs tx arr:
state_frame t=state_frame u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E (Snap & Carry);split;[exact(account_snapshot_frame s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(state_frame t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.

Lemma target_step_earlier sys s t bs tx arr:
88<=w2n bs ->account_snapshot s t bs tx ->prior_segment_frame s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L & Size & End).
exact(Prior b len x ltac:(lia) Size End Cell).
Qed.

Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->caller_table_links warmed ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
caller_table_links post /\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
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
pose proof(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Active (reached_trans _ _ _ _ _ _ At Entry)))as Hit.
destruct(output_nibble_order input ctxt s0 k out ext ex D Out Hit)as(owner & nib & B & Nib & Above).
destruct Before as(Tables & Before).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
assert(Area:exists b len,owns b len /\w2n b<=w2n key /\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(history_owned_recipient ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own)) Tables Area)as Layout.
pose proof(history_layout_ext_links input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Kept.
pose proof(history_layout_ext_snapshot input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
(caller_table_links_frame warmed ex eq_refl Links) Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout (withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Bound Nib Above Front
ltac:(lia) ltac:(lia) Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia) eq_refl U P
Clear (account_snapshot_frame sys warmed ex bs tx eq_refl Seed)
(proj1(caller_table_links_frame warmed ex eq_refl Links bs tx Bs Ts)) Call Cut). }
exact(account_snapshot_frame warmed ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) bs tx eq_refl
(account_snapshot_trans warmed ex ef bs tx
(account_snapshot_frame warmed warmed ex bs tx eq_refl(account_snapshot_start warmed bs tx)) Snap)). }
2:{ exact(caller_table_links_frame ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Kept). }
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End Qz35a8.

Module Qz35a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz260 Qz1622 Qz1684 Qz16f1 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614 Qz15e6.
Import Qz50.
Import Qz11fa Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzdd9 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.

Import Qz889 Qzc30 Qz183 Qze55 Qze58 Qzdd7.
Import Qz171d Qz1715 Qz1713 Qz1716 Qzdeb Qz39b.
Import Qz1718 Qz15fe Qz1617 Qze20 Qz164f.
Import Qzdee Qze15.
Import Qz1720.
Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz1712 Qz161d.
Import Qz1724 Qz1615 Qz1612 Qz1623 Qz1639 Qz1640.
Import Qz1725 Qz1727 Qz1728.
Import Qz1729 Qz171a Qz171e Qz679.
Import Qz172a.
Import Qz177a Qz172b Qz172d Qz1418 Qz1710 Qz171b Qz16f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz123d Qz17bc Qz17bb Qz177b Qz466 Qz464 Qzdff Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz1a98 Qz1a99 Qz17c0 Qz1a97 Qz17bf Qz1a94 Qz1a95 Qz17bd Qz1a96 Qz17ba Qz12c7 Qz944.
Import Qz177e Qz177d Qz177c Qz1733 Qz17be Qz1633.
Import Qz1a9b.
Import Qz1a9d Qz1a9c Qz17c1 Qz1a9a Qze00 Qz12cf Qz2a0 Qzfb8 Qz2f5 Qz1250.
Import Qz1a9e Qz17c2 Qz17c6 Qz15d7.
Local Opaque guest_table guestAst evaluate.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.






(* The key region of a pre-state read: aligned, below the heap, and apart from the bs+72 table. *)


(* A key region inside the low runtime prefix [88, bs+80) is apart from the bs+72 table. *)


(* htab_set on the bs+72 table keeps rollback_live and the linked slots. *)


Section RecordRead3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\linked_rows x bs tx msg.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* record_pre_state_read(addr) keeps P3, given that the address key region is aligned, below the heap and apart from the bs+72 table. *)


End RecordRead3.
End Qz35a9.

Module Qz35aa.
Import panProps.
Import Qz4d1 Qzdb Qz31c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz9be Qzafc Qz1107 Qz9bc Qz9c0 Qz5d6 Qz890 Qz9e3 Qzaea Qz436 Qz50 Qz13e5 Qz19b Qzdfe Qz9ec Qz2f5 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst system_fork_return.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import SourceSemantics.
Import Qz9c2 Qz9b6 Qz4dc Qz4bf Qz60f Qz5f2 Qzd05 Qz22 Qz437.
Lemma system_target_aligned {F}(start owner:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start body owner ->has_word owner(strlit "target")cell ->aligned 3 cell.
Proof.
intros M Base Owned Target.
destruct(system_target_origin start owner cell (proj1 M) Owned Target)as(name & Member & Bind).
destruct(system_fork_frame_with_prefix start owner (proj1 M) Owned)
as(entry & final & ret & last & At & Run & Frame & OwnerPath & Code & Prefix).
destruct(returned_fork_target_order start entry final name ret Member M Base At Run)
as(ptr & nib & Name & Nib & Al & Nlo & Sp).
assert(Key:keeps_key name after_fork_routine post_fork=true).
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys);exact((proj1(forallb_forall _ _))Keys name Member). }
assert(OwnerKey:FLOOKUP(globals last)name=FLOOKUP(globals owner)name).
{ pose proof((proj1(forallb_forall _ _))verify_system_target_allocations name Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
symmetry;exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Key OwnerPath)). }
assert(GlobalEq:globals last=globals final)by exact(f_equal (@globals 64 F) Frame).
rewrite <-GlobalEq,OwnerKey,Bind in Name;injection Name as <-.
exact Al.
Qed.




Import Qz35a9 Qz1733.
End Qz35aa.

Module Qz35ab.
Import Qz67b.
Import Qz327b Qz314f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd6a Qz1557 Qzd6b Qz18a0 Qz3055 Qz13e7 Qzd62 Qzdb Qze89 Qz1 Qze83 Qzea1 Qzd68 Qze9a Qz46 Qze5 Qz797 Qz183 Qz17 Qz2ff Qz2e4 Qze7a Qz7e Qz50 Qz327d Qzd77 Qzdd5 Qz1a3 Qz157e Qz162 Qz1c8 Qz189c Qz1551.
Open Scope N_scope.
Local Opaque evaluate.

Theorem history_copy_links {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->frame_record child ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
message_tables_owning s bs tx msg fence first owns ->caller_table_links s ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome false rv,t) ->
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\state_frame t=state_frame ended /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,ended) /\
((delegation_exit gate ended gate false rv /\message_tables_owning gate bs tx msg fence first owns /\
withdrawal_catalog_before gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links gate /\account_snapshot s gate bs tx /\prior_segment_frame s gate tx)
\/ exists end_arm key stop warmed fin,
reached delegation_guard_tail gate after_warming warmed /\
evaluate(after_warming,warmed)=(None,fin) /\state_frame end_arm=state_frame fin /\
has_word warmed(strlit "daddr")key /\aligned 3 key /\w2n bs<=w2n key /\w2n key+24<=w2n stop /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_before warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
caller_table_links warmed /\account_snapshot s warmed bs tx /\prior_segment_frame s warmed tx /\delegation_exit gate ended end_arm false rv).
Proof.
intros Cover M Msg Fr Handle G C First Warm Links Run.
destruct(returning_delegation_guard _ _ _ _ msg rv (proj1 M) (reached_root _ s) Msg Run)
as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(caller_table_links_frame s gate Frame Links)as Live.
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(active_block_transaction_tables(state_frame gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(withdrawal_catalog_before_same_frame s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Eval|]]].
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first owns Mg WarmGate Eval)
as[(_ & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;refine(conj Skip(conj WarmGate(conj Catalog (conj Live(conj(account_snapshot_frame s s gate bs tx Frame(account_snapshot_start s bs tx)) _))))).
intros b len x _ _ _ _;change(memory(state_frame gate)x=memory s x);now rewrite Frame. }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(Qz797.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_before gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
assert(Low:w2n bs<=w2n hp).
{ pose proof Gate as(h0 & os & fs & H & _ & _ & A & B & _);unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia. }
assert(Linked:caller_table_links copied).
{ refine(older_caller_links gate copied bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Gate Gc hp stop Ptr Top ltac:(lia) Domain Byte _ Live).
intros x a X _ L;unfold heap_ptr_at in X;rewrite Ptr in X;injection X as <-;exact(Keep a(or_introl L)). }
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:leaf_table_slot copied child 168 first).
{ split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact WarmCell]. }
destruct(history_warming_links copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)
(allocated_message_query hp stop owns Al Room) Linked Tail)
as(warmed & fin & Site & Finish & Last & Addr & Tables & Before & Good & Snap & Hold).
assert(Pre:account_snapshot s copied bs tx).
{ refine(account_snapshot_trans s gate copied bs tx
(account_snapshot_frame s s gate bs tx Frame(account_snapshot_start s bs tx)) _).
refine(active_account_rows gate copied bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp Gate Ptr _
Domain Byte (fun a _ E=>Keep a(or_introl E))).
destruct Gate as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exact(proj1(Bounds bs 80 (or_introl(or_introl(conj eq_refl eq_refl))))). }
assert(Held:prior_segment_frame s warmed tx).
{ intros b len x L Size Fit0 Cell.
pose proof Gate as(h0 & os & fs & H & _ & _ & A & B & _);unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(XEnd:w2n x+8<=w2n hp)by(unfold contained_word in Cell;lia). refine(eq_trans(Hold b len x L Size Fit0 Cell)(eq_trans(Keep x(or_introl XEnd)) _)).
change(memory(state_frame gate)x=memory s x);now rewrite Frame. }
exists end_arm,hp,stop,warmed,fin.
exact(conj(reached_trans _ _ _ _ _ _ At Site)(conj Finish(conj(eq_trans End Last)
(conj Addr(conj Al(conj Low(conj Room(conj Tables(conj Before(conj Good (conj(account_snapshot_trans s copied warmed bs tx Pre Snap)(conj Held Back)))))))))))).
Qed.
End Qz35ab.

Module Qz35ac.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz6b5 Qzdb Qz46 Qzefa Qzd77 Qz5 Qz9fd Qz6b0 Qz162 Qz9f7 Qz1175 Qzd66 Qz889 Qze55 Qze1d Qz1444 Qz189c.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Lemma history_outside_links {F}(s t:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->
message_tables_owning t bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros (hp & old & fresh & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BG & TG & _) Area Same Dom Byte Keep Links b u B U.
change(w2n hp<=scratchStart)in Max.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Same).
pose proof H as Ptr;unfold heap_ptr_at in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=account_index_table) ->
gas_cell s base(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
truncate_row t hp r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
gas_cell s base(record_offset spec)=Word(table_address item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item (in_or_app _ _ _ (or_introl I)))as(Ready & Apart).
assert(Eq:item=r)by(apply(reusable_address_unique s hp hp item r (fresh_instance_is_reusable s hp item Ready)(proj1 Tr));congruence).
subst item;apply(truncate_row_segments s t hp r Tr Dom Byte).
intros x len a Seg (Lo & Hi).
destruct Ready as(Base & Width & Stride & Contents).
pose proof(table_contents_segments _ _ _ _ _ _ Contents Base Stride x len Seg)as(_ & _ & Cap).
destruct(Apart fence (w2n first-w2n fence) x len Area Seg);apply Keep;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists hp,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r (or_introl(conj eq_refl I))Sr Tr)]].
- unfold heap_ptr_at in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists hp,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Keep;[exact Val| |]].
all:rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj(Row bs account_index_table q (or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb) Wb).
Qed.
End Qz35ac.

Module Qz35ad.
Import Qz327d.
Import Qz314f Qz3150 Qz46 Qzdea Qz1444 Qz67b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd6b Qzd62 Qz1585 Qzdb Qz4ab Qz2a5 Qze9e Qze81 Qzebe Qz46 Qze5 Qz17 Qz60f Qz4c6 Qz19d Qze95 Qz7e Qz35ac Qzd77 Qz5 Qz1d Qz189c Qz1551.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context (owns:word 64->N->Prop).
Hypothesis Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:handler_frame_cells child.
Hypothesis Fr:frame_record child.
Hypothesis Link:gas_cell en child 112=Word msg.

Local Lemma dispatch_link_frame (s t:state 64 F) p res depth:
call_global_check (strlit "heap_ptr")(preserves_key (strlit "heap_ptr") depth)p=true ->
reached dispatch_body en p s ->
message_tables_owning s bs tx msg fence first owns ->
message_tables_owning t bs tx msg fence first owns ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros Check At G New Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
pose proof(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound (strlit "heap_ptr") depth) p Check s t _
(path_code _ _ (proj1 M) _ _ At) Run)as EqHeap.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intro Links.
assert(OutsideWords:forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a).
{ intros a Old Outside.
apply Keep;[exact Old| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
}
split.
- exact(history_outside_links s t bs tx msg fence first owns G New (Cover _ _ (or_intror(conj eq_refl eq_refl))) EqHeap Domain Byte OutsideWords Links).
- split.
2:{ intros b len x L Size Fit Cell.
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Max;unfold contained_word in Cell;apply OutsideWords;lia. }
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _ & _ & Bl & _ & _ & Gr & _).
change(w2n h<=scratchStart)in Max.
refine(kept_account_snapshot s t bs tx h os Domain Byte Bl _ _).
+ intros i J;unfold gas_cell;apply OutsideWords;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
+ intros r I;assert(A0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Gr r A0)as(R & Away).
pose proof(fresh_instance_is_reusable s h r R)as Ready.
split;[exact Ready|].
intros b len x Seg Cell.
destruct Ready as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s h _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End0).
destruct(Away fence (w2n first-w2n fence)b len (Cover _ _ (or_intror(conj eq_refl eq_refl))) Seg);
unfold contained_word in Cell;apply OutsideWords;lia.
Qed.
Theorem history_result_links (s t:state 64 F):
reached dispatch_body en delegated_result_tail s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(delegated_result_tail,s)=(None,t) ->
caller_table_links s ->message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros At G Bound Run Links.
destruct(delegated_result_catalog_before en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link s t At G Bound Run)as(New & C).
split;[exact New|split;[exact C|]].
refine(dispatch_link_frame s t delegated_result_tail _ 0 ltac:(vm_compute;reflexivity) At G New Run _ Links).
intros a Below Outside Above;refine(delegated_result_away en child msg a (memory s a) M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i [<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem history_final_links (start s t:state 64 F) lower rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start dispatch_body en ->
reached dispatch_body en after_delegation_test s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
caller_table_links s ->message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\caller_table_links t /\account_snapshot s t bs tx /\prior_segment_frame s t tx.
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time Links.
destruct(final_dispatch_catalog_before en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link start s t lower rv Mapped Base Un Saved AtDispatch At G Bound Run Time)as(New & C).
split;[exact New|split;[exact C|]].
refine(dispatch_link_frame s t after_delegation_test _ 6 ltac:(vm_compute;reflexivity) At G New Run _ Links).
intros a Low Outside _.
exact(final_dispatch_heap_word start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia)) Run Time).
Qed.
End DispatchCatalog.
End Qz35ad.

Module Qz35ae.
Import Qz314f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6a Qzd6b Qz18a0 Qz29d Qzd62 Qzdb Qz3 Qz4ab Qze89 Qz1 Qze81 Qz437 Qzd68 Qz436 Qze5 Qz22 Qz183 Qz17 Qzdfe Qz2ff Qz60f Qz2e4 Qze7a Qz4c6 Qze9c Qz7e Qz9ff Qz50 Qz35ab Qz35a8 Qz35ad Qzd77 Qz1a3 Qz5 Qz1d Qz9ec Qz157e Qz189c Qz1551.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
has_word post(strlit "msg")msg ->message_warm_handle post child msg ->
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot post msg 152 first ->message_tables_owning post bs tx msg fence first base ->caller_table_links post ->
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome false rv,resumed) ->
caller_table_links ended /\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(history_copy_links post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase (path_mapped _ _ _ _ Md Post) Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate & last & Gate & Exit & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
caller_table_links s ->target_step sys post s bs tx arr ->caller_table_links ended /\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(history_final_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_ & _ & Kept & Step & Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr (eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap (target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(caller_table_links_frame last ended (eq_trans Return Exit) Kept). }
destruct Cases as[((At & Eval) & WarmGate & Catalog & L & SkipSnap & SkipKeep)|
(end_arm & key & stop & warmed & fin & Warmed & WarmRun & ArmFrame & Address & Al & Low & Room & WarmTables & Before & Good & WarmSnap & WarmKeep & AfterArm & Eval)].
- exact(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval L (target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(reached_trans _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room Low Good WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & Links & ExtSnap).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(history_result_links dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables & AfterCatalog & Held & ResultSnap & ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr (target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(caller_table_links_frame tail end_arm Frame Held)|exact EndSnap].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qz35ae.

Module Qz35af.
Import Qz35a8 Qz359f Qz35a5.
Import Qz314f Qz35a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qzd6b Qz18a0 Qz66d Qz29d Qze77 Qzd62 Qzdb Qz3 Qz2f5 Qze89 Qz1 Qzea8 Qze7e Qz4c8 Qz352 Qze8f Qz436 Qz46 Qze5 Qz941 Qz22 Qz183 Qz17 Qzeb7 Qzdfe Qz9e3 Qz146f Qz2ff Qz60f Qz2e4 Qze7a Qz4c6 Qz7e Qz9ff Qz50 Qz35a5 Qz35ae Qzd77 Qz1a3 Qz5 Qz67b Qz6de Qz1d Qz9ec Qz157e Qz157d Qzd66 Qz1c8 Qz189c Qz1551.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Theorem history_dispatch_links input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome false rv,t) ->lower<=clock t ->
(forall ptr,gas_cell s msg 24=Word ptr ->aligned 3 ptr /\w2n sponge_frontier<=w2n ptr /\
forall nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->
caller_table_links s ->caller_table_links t /\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site false _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome false rv,end_))in R.
destruct(unary_finished_with_continuation false dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
destruct(Geometry ptr Word)as(Al & Sp & Low).
destruct(output_nibble_order input ctxt s0 k out dispatch_body s D Out Site)as(owner & nib & B & Nib & Above).
assert(NibE:FLOOKUP(globals ent)nibble_key=Some(ValWord nib)).
{ change(FLOOKUP(globals(state_frame ent))nibble_key=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(history_ext_links input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as Held.
pose proof(history_ext_snapshot input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE (Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd
Al Lo Hi Addr U P (caller_table_links_frame s ent (eq_trans En Same) Live) Call Cut)as ReadSnap.
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:caller_table_links t /\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _ (proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(account_snapshot_trans s ent ef bs tx
(account_snapshot_frame s s ent bs tx (eq_trans En Same)(account_snapshot_start s bs tx)) ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BsE & TsE & _).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out (reached_trans _ _ _ _ _ _ Site Visit)
(history_recipient_layout ent bs pl rows n bo arr tx log buf ptr
(message_group_block_rows ent bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover Operand) Lo Hi)
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before) Base NibE ltac:(pose proof(Low nib Nib);lia) Front
(Low nib Nib) Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia) Addr U P Clear
(account_snapshot_frame sys s ent bs tx (eq_trans En Same) Seed)
(proj1(caller_table_links_frame s ent (eq_trans En Same) Live bs tx BsE TsE)) Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(state_frame ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run
ltac:(now rewrite Exit) Cover Message _
(message_group_block_rows post bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns Cover FinalTables)
(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)
_ FinalTables (caller_table_links_frame ef post Frame Held) Tail).
all: assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a)
by(intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(reached_domain _ _ _ _ Next).
- unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & FrameLow);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz35af.

Module Qz35b0.
Import Qz35a8 Qz3498 Qz1654.
Import Qz314f Qz3144 Qz3145 Qzd78 Qz9fd Qz162.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz18a0 Qz3057 Qzcdb Qz29d Qzd62 Qzdb Qz3 Qz1 Qz14f7 Qz437 Qzd68 Qz46 Qz941 Qz22 Qzce5 Qz35aa Qz797 Qzebc Qz17 Qz2a3 Qzebb Qz2ff Qz60f Qz4c6 Qz1574 Qz19d Qz263e Qz7e Qz9ff Qz15b2 Qz50 Qz51 Qz10dc Qz359a Qz35af Qz4b9 Qz1a3 Qz5 Qz6de Qz1d Qz1f54 Qz1595 Qz1575 Qz3599 Qz1c8 Qz1143 Qz189c.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Lemma unchanged_account_snapshot {F}(x y:state 64 F)bs tx:
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->account_snapshot x y bs tx.
Proof.
intros Mem D B;split.
- intros spec I z h br R Name Keep;split;[unfold gas_cell in *;now rewrite Mem|].
intros b len a Seg Cell;rewrite Mem;exact(Keep b len a Seg Cell).
- intros X Prev hp r (Base & Width & Wide & Live) Slot b len Seg Early.
refine(Prev hp r (conj Base(conj Width(conj Wide _))) _ b len Seg Early).
+ refine(reusable_contents_frame y x hp hp _ _ _ (table_lanes r) _ Live (N.le_refl _) Width eq_refl (eq_sym D)(eq_sym B) _).
intros;now rewrite Mem.
+ unfold gas_cell in *;now rewrite Mem in Slot.
Qed.
End Qz35b0.

Module Qz35b1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd95 Qzf0a Qzdb Qz1 Qz191 Qz4d0 Qz2a3 Qz3a4 Qzf51 Qz3a5 Qz60f Qz321 Qz196 Qz19d Qz630 Qz7e Qz843 Qz6d7 Qzc2c Qz4b9 Qz1a3 Qz5 Qz1d Qzdca Qz1a2 Qz9d3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Parameters SourceSemantics.
Lemma history_open_links input ctxt s0 k lower s t frame msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart ->

evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
((forall i,i=152 \/ i=160 ->exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart) ->
child_message_links after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz7e.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
exists after,last;split;[exact TailSite|split;[exact Exec|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
destruct(opened_message_access_handles input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab Sized Bm Slot Tabs)as((tb & _ & H168 & H152) & L176 & _).
split;[|exact L176].
unfold load_table;unfold gas_cell in H168,H152;change(memory after)with(memory mid);rewrite H168,H152;reflexivity.
Qed.
End Qz35b1.

Module Qz35b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz66d Qz9b7 Qze77 Qzdb Qz3 Qz2f5 Qz4ab Qze89 Qz1 Qzea1 Qzec4 Qze9e Qzea8 Qzeb8 Qze81 Qze7e Qz1144 Qz4c8 Qz437 Qzd68 Qzebe Qz352 Qze9a Qze8f Qzec3 Qz436 Qz46 Qze5 Qz22 Qz183 Qz17 Qze92 Qzdfc Qzdfe Qz2ff Qz60f Qz2e4 Qze7a Qz4c6 Qz19d Qz7e Qz9ff Qz50 Qzdd5 Qz1a3 Qz5 Qz67b Qz6de Qz1d Qzdd4 Qz162 Qzd66 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem history_guard_access_words input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
(j=168 \/j=176) ->dispatch_order en(child+n2w j)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg (j-16)=gas_cell gate msg (j-16) /\gas_cell ended child j=gas_cell gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Range:168<=j<=176)by lia.
assert(Safe:untouched_dispatch_slot j /\ j<>64 /\ j<>184)by(destruct J as[->| ->];unfold untouched_dispatch_slot;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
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
set(x:=(msg+n2w (j-16))%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+(j-16))by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad].
- exact(final_dispatch_slot en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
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
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];destruct J as[->| ->];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_slot en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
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
Theorem history_dispatch_access_words input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
(j=168 \/j=176) ->dispatch_order en(child+n2w j)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended msg (j-16)=gas_cell en msg (j-16) /\gas_cell ended child j=gas_cell en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord J OrdLink Run.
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
destruct(history_guard_access_words input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor J OrdLink Handle R)as(MsgKeep & Held).
split.
{ change(gas_cell(state_frame ended)msg (j-16)=gas_cell en msg (j-16));rewrite Final,Exit,Z.
change(gas_cell z msg (j-16)=gas_cell en msg (j-16));rewrite MsgKeep;unfold gas_cell;apply Obs.
left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(gas_cell(state_frame ended)child j=gas_cell en child j);rewrite Final,Exit,Z;change(gas_cell z child j=gas_cell en child j).
rewrite Held;unfold gas_cell;apply Obs;right;split;[assert(j<=232)by(destruct J as[->| ->];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qz35b2.

Module Qz35b3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz35b2 Qz843 Qzf0a Qz11e9 Qzd6b Qze77 Qzdb Qz3 Qz4ab Qze89 Qze8e Qz437 Qz436 Qz46 Qz22 Qzebc Qz183 Qz17 Qz2a3 Qzdfe Qz9e0 Qzebb Qzdc9 Qz2ff Qz60f Qz2e4 Qz2d92 Qz19d Qz263e Qz7e Qz9ff Qz15b2 Qz50 Qz4b9 Qz1a3 Qz5 Qz6de Qz1d Qz1146 Qz162 Qzde9 Qz1143.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem history_preparation_height input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
reached(function_body guestFn_process_unchecked_system_transaction)sys prepared post ->child_message_links s child msg ->gas_cell post child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell post msg 32=Word ptr) /\child_message_links post child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run AtPost Links.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(reached_system_preparation_succeeded sys s post (path_code _ _ (proj1 M0) _ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
pose proof(initialized_preparation_height input ctxt s0 k s child D
(reached_trans _ _ _ _ _ _ Root (child_tail_preparation_site s))(proj1(proj2 Layout)))as Height.
assert(Keep:forall finish,journal_child_exit false s finish t (ValWord child) ->
gas_cell finish child 16=gas_cell s child 16 ->gas_cell finish msg 32=gas_cell s msg 32 ->child_message_links finish child msg ->gas_cell post child 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell post msg 32=Word ptr) /\child_message_links post child msg).
{ intros finish (z & Site & Eq & Tail) S R Lk.
assert(z=post)by(exact(unique_system_prepared sys z post (path_code _ _ (proj1 M0) _ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split.
2:{ split;[|exact(child_message_links_frame finish post child msg (f_equal fst Eq) Lk)].
destruct Inputs as(ptr & Low & High & _ & Field & _).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite <-Field,<-R;unfold gas_cell;now rewrite(f_equal fst Eq:memory post=memory finish). }
rewrite <-Height,<-S;unfold gas_cell;now rewrite(f_equal fst Eq:memory post=memory finish). }
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Cause)].
{ exact(Keep s Skip eq_refl eq_refl Links). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from Qz1d.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz1d.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:dispatch_order dispatch(child+n2w 168)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Keep finish Exit).
assert(Words:forall j,List.In j [8;16;232] ->gas_cell finish child j=gas_cell s child j).
{ intros j Member;assert(O:dispatch_order dispatch(child+n2w j)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_stack_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(gas_cell(state_frame finish)child j=gas_cell s child j);rewrite End;change(gas_cell ended child j=gas_cell s child j);rewrite Held.
change(gas_cell(state_frame dispatch)child j=gas_cell s child j);rewrite Frame;change(gas_cell depth child j=gas_cell s child j);unfold gas_cell;now rewrite Mem. }

- apply Words;cbn;auto.
- assert(O:dispatch_order dispatch(child+n2w 112)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_recipient input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys
(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))
U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval)as R32.
change(gas_cell(state_frame finish)msg 32=gas_cell s msg 32);rewrite End;change(gas_cell ended msg 32=gas_cell s msg 32);rewrite R32.
change(gas_cell(state_frame dispatch)msg 32=gas_cell s msg 32);rewrite Frame;unfold gas_cell;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem).
- assert(Pair:forall j,j=168 \/j=176 ->
gas_cell finish msg (j-16)=gas_cell s msg (j-16) /\gas_cell finish child j=gas_cell s child j).
{ intros j J.
assert(O:dispatch_order dispatch(child+n2w j)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
destruct(history_dispatch_access_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys
(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))
U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord J O Eval)as(Wm & Wc).
unfold gas_cell in Wm,Wc|-*.
rewrite(f_equal (@memory _ _) End:memory finish=memory ended),Wm,Wc,(f_equal (@memory _ _) Frame:memory dispatch=memory depth),Mem;auto. }
destruct(Pair 168 (or_introl eq_refl))as(MA & CA).
destruct(Pair 176 (or_intror eq_refl))as(MK & CK).
change(168-16)with 152 in MA;change(176-16)with 160 in MK.
unfold child_message_links,load_table;unfold gas_cell in MA,CA,MK,CK.
rewrite MA,CA,MK,CK;exact Links.
Qed.
End Qz35b3.

Module Qz35b4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6a Qzd6b Qz29d Qze77 Qzd62 Qzdb Qzec7 Qz3 Qz1 Qz14f7 Qzd68 Qz436 Qzd8a Qz183 Qz2a3 Qzdfe Qzdc9 Qz3a5 Qz60f Qz15b0 Qz1574 Qz19d Qz263e Qz7e Qz15b2 Qz50 Qzd77 Qz4b9 Qz1a3 Qz5 Qz1d Qz156d Qz5f5 Qz3599 Qz1143 Qz1551.
Import Qz35b1 Qze8c Qzf0a Qz35b3 Qze9c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qzd62.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem history_prepared_tables input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->
exists after before last packet tx log buf dir floor msg fence first stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\has_word after(strlit "msg")msg /\
reached process_child_tail after prepared ready /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning ready bs tx msg fence first owns /\
withdrawal_catalog_before ready bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\gas_cell ready child 16=Word(n2w 0) /\
gas_cell ready child 112=Word msg /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell ready msg 32=Word ptr) /\child_message_links ready child msg.
Proof.
intros D start Out Sys U P Time Run Prior Cell Scope Call.
set(Pub:=fun (tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
forall y f z,reached body sys process_child_tail y ->
evaluate(process_child_tail,y)=(Some(panSem.Return(ValWord f)),z) ->
has_word y(strlit "msg")msg /\gas_cell ready f 16=Word(n2w 0) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell ready msg 32=Word ptr) /\child_message_links ready f msg).
assert(Data: (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
Pub tx log buf directory msg fence first floor packet stop mid returned)).
{ pose proof(returning_system_runtime_result_path input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as ProcessData.
destruct ProcessData as(process & mid & opened0 & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Tmid & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
exists process,mid,opened0,msg,te,wrapper,returned,before,last,packet,tx,log,buf,directory,floor,fence,first.
do 26(split;[assumption|]).
split;[exists target;auto|].
exists stop;split;[exact Reservation|].
destruct Results as(Room & Ext & _).
split;[exact Room|split;[exact Ext|]].
intros y f z Hit Eval.
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
assert(Un:unpaired_releases_from Qz1d.entry_call start(lower+1))
by(intros p x callee args b ls sh C0 S0 A E B Arenas;exact(U p x callee args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1d.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_before input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Root Body) Name Empty Reservation Inputs C Process Tmid)
as(other & last0 & TailAt & Tail0 & _ & _ & _ & Msg & Layout & _ & Link & Env & Handle & Recipient & _ & Wa & _).
assert(other=y).
{ apply(unique_system_preparation sys other y (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Root)).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Body TailAt)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Hit(child_tail_preparation_site y)). }
subst other;rewrite Eval in Tail0;injection Tail0 as Eq _;subst opened0.
split;[exact Msg|].
destruct(history_open_links input ctxt s0 k lower process mid f msg D Un Pn
(reached_trans _ _ _ _ _ _ Root Body) Name (proj1 Empty) Process Tmid)as(a & z0 & Open & _ & Links).
assert(a=y).
{ apply(unique_system_preparation sys a y (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Root)).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Body Open)(child_tail_preparation_site a)).
- exact(reached_trans _ _ _ _ _ _ Hit(child_tail_preparation_site y)). }
subst a.
exact(history_preparation_height input ctxt s0 k sys y z ready lower f msg te bs pl rows n bo arr tx log (builder buf) fence first
D Root Hit U P ltac:(rewrite Run;exact Time) Layout Link Env Recipient
(narrow_message_tables y bs tx msg fence first _ _ Cover Wa) Order Front Handle Eval Scope (Links(message_access_handles process bs tx msg fence first _ Warm))). }
destruct(preparation_catalog_from_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv Pub D Out Sys U P Time Run Prior Cell Data)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_system_preparation_succeeded sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\active_child launch opened /\
message_tables_owning launch bs tx msg fence first (Qzd68.add_interval
(message_table_regions bs pl rows n bo arr tx log(Qzd62.BuilderKeyBuffer buf)fence first) packet stop) /\withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & code_value & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(unique_system_prepared sys ready launch C Scope (reached_trans _ _ _ _ _ _ At R)));subst launch.
destruct Publish as(_ & _ & _ & _ & Room & Ext & Msg).
exists after,before,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
destruct(Msg after opened tailfin At Tail)as(LocalMsg & Height & Recipient).
rewrite Call in E;injection E as Eq _;subst opened.
do 12(split;[assumption|]);exact(conj Height(conj Link Recipient)).
Qed.
End Qz35b4.

Module Qz35b5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ab Qz15aa Qzd8e Qz1551 Qzd6b Qzd77 Qzd62 Qze5 Qzd8a Qz60f Qz322 Qz191 Qzd95 Qz1a3 Qz50 Qz51 Qz9ff Qz2a3 Qz2a0 Qz1bf Qz5 Qz3 Qz19d Qz7e Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz15ac Qz15ad.
Import Qz15ae Qz15af Qzec9 Qz2dc2 Qz5f5 Qz31c Qzcdb Qz1 Qz941 Qze5 Qzd8a Qzdb Qz437.
Theorem system_prepared_driver_words input ctxt s0 k sys s t child lower msg target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
system_launch_operand sys ->has_word sys(strlit "target")target ->
reached (function_body guestFn_process_unchecked_system_transaction)sys prepared s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->active_child s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
gas_cell s child 112=Word msg ->gas_cell s msg 136=Word(n2w 0) ->
(gas_cell s msg 168=Word(n2w 1) \/gas_cell s msg 104=Word target) ->
(gas_cell s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->
w2n msg+176<=scratchStart ->w2n target<scratchStart ->
exists head last rv,reached prepared s driver head /\evaluate(driver,head)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\(exists u,caller_path(before_call "frame_start")process_launch_tail u prepared s /\quiet_system_message u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Sys Miss Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:unpaired_releases_from Qz1d.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1d.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(prepared_driver_older_words input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)
as(launch & head & last & rv & Path & Visit & At & Drive & End & Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(snapshot_older_words input ctxt s0 k lower s launch D Un Pn Root ltac:(lia) Path)as(Names & _).
assert(A:active_child launch child)by(unfold active_child;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(reached_return_time _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(process_launch_tail,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(initialized_launch_record input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia) A)as(rec & Fr & Cur & Floor & Gap).
rewrite Names in Cur.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:quiet_system_message launch child).
{ refine(snapshot_system_recipient_quiet s launch child rec msg target (path_code _ _ C _ _ Root) Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(Miss target Target launch (reached_trans _ _ _ _ _ _ Scope Visit) (eq_trans Held Saved)). }
destruct(frame_record_room child Fr)as(H & _);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(reached_trans _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj (ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End Qz35b5.

Module Qz35b6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ab Qz15aa Qzd8e Qz1551 Qzd6b Qzd77 Qzd62 Qze5 Qzd8a Qz60f Qz322 Qz191 Qzd95 Qz1a3 Qz50 Qz51 Qz9ff Qz2a3 Qz2a0 Qz1bf Qz5 Qz3 Qz19d Qz7e Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz15ac Qz15ad.
Import Qz15ae Qz15af Qzec9 Qz1130 Qz5f5 Qz31c Qzcdb Qz1 Qz941 Qze5 Qzd8a Qzdb Qz437.
Import Qz15b1 Qz15b2 Qz35b5 Qz2dc2 Qz1143 Qz14f7 Qz29d Qz3a5 Qz4b9 Qzec7 Qzec6 Qzebc Qz1587 Qzd6b Qz162 Qz15b4 Qz15b5 Qz1221 Qz1551.
Local Abbreviation builder:=Qzd62.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem system_prepared_driver_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
system_launch_operand sys ->
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->active_child ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=Qzd68.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
message_tables_owning head bs tx msg fence first owns /\withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(before_call "frame_start")process_launch_tail u prepared ready /\quiet_system_message u child.
Proof.
intros D start Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(returning_system_catalog_preparation_outcome input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_system_preparation_succeeded sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\active_child launch opened /\
message_tables_owning launch bs tx msg fence first (Qzd68.add_interval
(message_table_regions bs pl rows n bo arr tx log(Qzd62.BuilderKeyBuffer buf)fence first) packet stop) /\withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & code_value & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(unique_system_prepared sys ready launch C Scope (reached_trans _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as <- <-.
pose proof G as(h & os & fs & ws & _ & _ & Max & BsEnd & TxEnd & Gap & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Choices:gas_cell ready msg 168=Word(n2w 1) \/gas_cell ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:gas_cell ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(system_prepared_driver_words input ctxt s0 k sys ready t child lower msg target D (reached_trans _ _ _ _ _ _ Out Sys) Miss Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia) ltac:(lia))
as(head & z & ret & Head & Drive & Back & (launch & Path & Quiet) & Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:unpaired_releases_from Qz1d.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1d.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope))as Global.
set(owns:=Qzd68.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(prepared_owned_catalog_driver input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn Global Cut Ev (fun b len Own=>or_introl Own) G Bnd Call)as(u & uend & actual & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(launch=u)by(exact(caller_path_deterministic _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(unique_system_driver sys actual head C (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ Visit Site))(reached_trans _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End Qz35b6.

Module Qz35b7.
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
Import Qz14be Qz14f3 Qz1550 Qz14e7 Qz1431 Qz2b94 Qz30f9 Qz2b95 Qz2b66 Qz1a23 Qz5 Qz67b.
Import Qz32aa Qz18a4 Qz1552 Qzf0b Qz175c Qz19a2 Qzd77 Qz1551 Qz9fd Qz1757.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_bound_entry (s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor (fence:word 64) packet bytes:
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) ->w2n fence<=w2n packet ->
history_zone_gap s dir fence (dimword 64) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros Catalog Room Gap.
destruct(seed_runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) Catalog)as(hp & parts & records & zones & old & fresh & index & H & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
assert(IX:forall b len,instance_segments index b len ->segment_apart b len packet bytes).
{ intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia. }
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

Theorem history_register_entry (s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes:
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n fence) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
history_zone_gap s dir tx (dimword 64) ->message_warm_order s msg ->
registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M Catalog Own Room (h & ps & rs & zs & D & Gap) (A & K).
pose proof M as(_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _).
assert(Fit:w2n fence<=w2n packet)by lia.
assert(L:history_zone_gap s dir fence (dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(Gap ad j b len R Z);unfold segment_apart in *;left;pose proof(w2n_lt b);lia. }
pose proof(history_bound_entry s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Fit L)as Bounded.
destruct(register_scan_from_warm_order s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(seed_owned_runtime_tables s bs tx msg fence first owns M) Own Fit Bounded A K)
as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & _) & IX).
split;[exact Tables|].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End Qz35b7.

Module Qz35b8.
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
Import Parameters.
Import Qz2a0 Qz2c8 Qzdb Qz3 Qz4ab Qz1 Qz2df Qz2d9 Qzef8 Qz46 Qz2b2 Qze5 Qzd8c Qzd8a Qz191 Qz17 Qz2a3 Qz2e4 Qzef9 Qzd8e Qz50 Qz51 Qz322 Qz469 Qz5 Qz2ef Qz2ed Qzed0 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section StartupFields.
Variable offset:N.
Hypothesis Slot:offset=112 \/offset=168 \/offset=176.
Lemma exception_stack_pointer {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev offset=gas_cell s ev offset.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i [112;168;176] ->active_cell t ev rec (ev+n2w i)%w (gas_cell s ev i)).
{ intros i In;apply(mapped_handler_cell s t ev rec err rv _ _ M Empty (conj Ev(conj Cur eq_refl)) Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep offset ltac:(cbn;intuition)))).
Qed.
Lemma pointer_same_data {F}(s t:state 64 F) ev:memory_globals t=memory_globals s ->gas_cell t ev offset=gas_cell s ev offset.
Proof. intro E;unfold gas_cell;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem quiet_start_pointer {F}(s t:state 64 F) ev rec ret:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->gas_cell t ev offset=gas_cell s ev offset.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & Cur & Empty & St).
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:gas_cell before ev offset=gas_cell s ev offset /\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
split;[exact(pointer_same_data s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst)(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
destruct(startup_stack_data s st ev rec Same Live)as(V & R & B & P).
pose proof(exception_stack_pointer st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_ & Cu & _).
split;[rewrite(pointer_same_data u before ev(f_equal (@memory_globals F) Res)),Height;exact(pointer_same_data s st ev Same)|change(FLOOKUP(globals(state_frame before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H & CurB);rewrite(pointer_same_data last t ev End),<-H.
destruct(startup_tail_writes _ _ _ _ CurB Tail)as(_ & [Same|(_ & Safe)]);unfold gas_cell;[now rewrite Same|apply Safe].
assert(Max:offset<=176)by lia.
intro E;apply(f_equal w2n)in E;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma snapshot_pointer {F}(s u:state 64 F)ev rec:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->gas_cell u ev offset=gas_cell s ev offset.
Proof.
intros C Fr Gap R Path;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
assert(Max:offset<=176)by lia.
destruct(snapshot_effect s last rec C R Snap)as(_ & Keep);rewrite(pointer_same_data last u ev(eq_sym Same));unfold gas_cell;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End StartupFields.
End Qz35b8.

Module Qz35b9.
Import Qz19a2.
Import Qz327d Qz67b.
Import Qzf0b Qz3151 Qz314f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6a Qzd6b Qz29d Qze77 Qzd62 Qzdb Qzec7 Qz3 Qz1 Qz14f7 Qzd68 Qz436 Qzd8a Qz183 Qz2a3 Qzdfe Qzdc9 Qz3a5 Qz60f Qz15b0 Qz1574 Qz263e Qz7e Qz15b2 Qz50 Qzd77 Qz4b9 Qz1a3 Qz5 Qz1d Qz156d Qz5f5 Qz3599 Qz1143 Qz1551.
Import Qz35b4 Qz3506 Qz32a3 Qz9ec Qz2dc2 Qz9ff Qz35b6 Qz15b5 Qz15b4 Qzd8e Qz2a0 Qz9fd Qz468 Qz1e18 Qz14e9 Qz322 Qz191 Qz5f4.
Import Qz35b7 Qz34e5 Qz32ba Qz32a9 Qz18a4 Qz2aaf Qz1911 Qz162 Qz19d.
Import Qzed0 Qz3055 Qzeb7 Qz1c8 Qz797 Qz189c Qz10dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation builder:=Qzd62.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qzf0a Qz843 Qz46 Qz35b8 Qz15ac Qze9c Qz15ad Qz2aab Qzef9 Qz21da Qz1748 Qz21de Qz2f0 Qz1221 Qz22 Qz2ff Qz17 Qz2cd.

Theorem history_driver_tables input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
entry_cache start sys bs arr ->w2n bs+80<=w2n(block_key_address bs) ->w2n sponge_frontier<=w2n bs ->
system_launch_operand sys ->
exists after launch launched child head before mark packet tx log buf dir floor msg fence first stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\has_word after(strlit "msg")msg /\
reached process_child_tail after process_launch_tail launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\active_child launch child /\quiet_system_message launch child /\
active_message_tables launch bs pl rows n bo arr tx log(builder buf)msg fence first /\
reached process_launch_tail launch driver head /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_call,before)=(None,mark) /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning head bs tx msg fence first owns /\
withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
(message_warm_order head msg /\registered_heap head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)) /\
driver_stack_placed head /\(forall ev,active_child head ev ->cell_nat head ev 16=0) /\
(forall ev,active_child head ev ->gas_cell head ev 112=Word msg) /\
(exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell head msg 32=Word ptr) /\
(forall ev,active_child head ev ->child_message_links head ev msg) /\
(exists ready,reached process_child_tail after prepared ready /\account_snapshot ready head bs tx /\prior_segment_frame ready head tx /\(caller_table_links ready ->caller_table_links head)).
Proof.
intros D start Out Sys U P Time Run Prior Cell Cache Lo Sponge Miss.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
destruct(history_prepared_credit input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Root U P Time Run Prior Cache Lo Sponge)
as(ready & child & rec & fee & Scope & (t & Call) & Fr & Gap & (Ev & Cur & _) & _).
pose proof(reached_return_time _ _ _ _ Scope)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
assert(Cut:lower<=clock t)by lia.
destruct(history_prepared_tables input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t D Out Sys U P Time Run Prior Cell Scope Call)
as(after & before & last & packet & tx & log & buf & dir & floor & msg & fence & first & stop &
J & At & Msg & To & Seen & Output & Both & Geo & Room & Ext & G & Bnd & Zero & Link & Recipient & Links).
rewrite system_incorporate_shape in Both.
destruct(returning_sequence system_incorporate_call system_mark_dec _ _ _ eq_refl Both)as(mark & Inc & Mark).
destruct(system_prepared_driver_launch input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child
D Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut)
as(_ & _ & _ & _ & _ & _ & _ & _ & actual & Pa & Q).
destruct(raised_transaction_cut _ _ _ U P)as(Un & Pn).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(prepared_owned_catalog_driver input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn (reached_trans _ _ _ _ _ _ Root Scope) Cut Ev (fun b len Own=>or_introl Own) G Bnd Call)
as(u & uend & head & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(actual=u)by exact(caller_path_deterministic _ _ actual u _ _ Pa Pu);subst actual.
exists after,u,uend,child,head,before,mark,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
do 3(split;[assumption|]).
split;[exact(reached_trans _ _ _ _ _ _ To Visit)|].
do 3(split;[assumption|]).
split;[exact(narrow_message_tables u bs tx msg fence first owns _ (fun b len Own=>or_introl Own) Gu)|].
do 7(split;[assumption|]).
destruct(W Q)as(Tables & Catalog).
split;[exact Tables|split;[exact Catalog|]].
assert(V:reached body sys process_launch_tail u)by exact(reached_trans _ _ _ _ _ _ Scope Visit).
split.
- pose proof Catalog as(_ & _ & _ & _ & (_ & Account & _) & _).
pose proof Gu as(h & os & fs & ws & Ptr & _ & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
assert(Cap:forall hp,heap_ptr_at u hp ->w2n hp<=scratchStart).
{ intros hp H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact Hi. }
destruct(history_head_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after u uend head child tx log dir
_ (unrestricted_seed sys bo arr pl rows n bs cell Prior) D Out Sys U P Time Run Prior Cell At J
(reached_trans _ _ _ _ _ _ To Visit) Eval Ac Q Ts Site Cap Account)as(Reads & Warm).
split;[exact(Warm msg Msg)|].
exact(history_register_entry head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet
(w2n stop-w2n packet) Tables Catalog (or_intror(conj eq_refl eq_refl)) Room
(history_zone_start head dir _ tx Reads)(Warm msg Msg)).
- pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(launch_buffer_at_quiet_driver input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell ready u u uend child head
D U P Out Sys Root Time Run Prior Cell Scope ltac:(lia) Pu eq_refl V Tc Ac Q Eval Site)
as(_ & Stack & _).
split;[exact Stack|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root V)as Launch.
pose proof(reached_trans _ _ _ _ _ _ Root Scope)as Ready.
pose proof(path_code _ _ (proj1 M) _ _ Ready)as Cr.
pose proof(actual_system_prepared_stack input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child
D Out Sys U P Time Run Prior Cell Scope Ev)as Placed.
pose proof(installed_frame_words input ctxt s0 k _ _ ready(strlit "evm_empty") D Ready ltac:(cbn;auto))as Empty.
assert(St:startup_stack ready child rec)by exact(conj Ev(conj Cur(conj Empty Placed))).
pose proof(snapshot_stack ready u child rec Cr Fr Gap St Pu)as Su.
pose proof(snapshot_height ready u child rec Cr Fr Gap Cur Pu)as Z.
destruct(launch_driver_older_words input ctxt s0 k lower u uend child D Un Pn Launch Tc Ac Eval)
as(en & mid & r & h & final & ret & En & EnFrame & Body & H & HFrame & _ & _ & Older).
assert(h=head)by exact(unique_system_driver sys h head (path_code _ _ (proj1 M) _ _ Root)
(reached_trans _ _ _ _ _ _ V H)(reached_trans _ _ _ _ _ _ V Site));subst h.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Launch) En)as Me.
assert(Se:startup_stack en child rec)by(change(startup_stack(state_frame en)child rec);now rewrite EnFrame).
assert(Qe:quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite EnFrame).
assert(A:active_child head child).
{ change(active_child(state_frame head)child);rewrite HFrame;exact(proj1(quiet_start_stack en mid child rec r Me Fr Gap Se Qe Body)). }
assert(Unique:forall ev,active_child head ev ->ev=child).
{ intros ev Act;unfold active_child in Act,A;rewrite A in Act;now injection Act. }
assert(HighWord:forall i,i=112 \/i=168 \/i=176 ->gas_cell head child i=gas_cell ready child i).
{ intros i Slot.
change(gas_cell(state_frame head)child i=gas_cell ready child i);rewrite HFrame.
change(gas_cell mid child i=gas_cell ready child i);rewrite(quiet_start_pointer i Slot en mid child rec r Me Fr Gap Se Qe Body).
change(gas_cell(state_frame en)child i=gas_cell ready child i);rewrite EnFrame.
exact(snapshot_pointer i Slot ready u child rec Cr Fr Gap Cur Pu). }
assert(LowWord:forall i,i<=168 ->gas_cell head msg i=gas_cell ready msg i).
{ intros i I.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
pose proof Gu as(hp & os & fs & ws & _ & _ & Cap & _ & _ & _ & Size & Top & _).
change(w2n hp<=scratchStart)in Cap.
assert(B:w2n(msg+n2w i)%w<scratchStart).
{ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold gas_cell;rewrite(Older Q _ B);exact(Old _ B). }
split;[|split;[|split;[|split]]].
2:{ intros ev Act;rewrite(Unique ev Act),(HighWord 112 (or_introl eq_refl));exact Link. }
2:{ destruct Recipient as(ptr & Low & High & Field).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite LowWord by lia;exact Field. }
2:{ intros ev Act;rewrite(Unique ev Act).
unfold gas_cell in HighWord,LowWord;unfold child_message_links,load_table.
rewrite !HighWord by lia;rewrite !LowWord by lia;exact Links. }
2:{ exists ready;split;[exact To|].
pose proof G as(hp & os & fs & ws & Ptr & _ & Cap & _).
change(w2n hp<=scratchStart)in Cap.
destruct Se as(Act & Cont & Em & Place).
destruct(quiet_start_keys en mid child rec r (cons (strlit "heap_ptr") nil)
ltac:(vm_compute;reflexivity) Me Em Act Cont Fr Gap Qe Body)as(Keys & _).
assert(Ph:heap_ptr_at head hp).
{ change(heap_ptr_at(state_frame head)hp);rewrite HFrame.
change(heap_ptr_at mid hp);unfold heap_ptr_at;rewrite Keys by(cbn;auto).
change(heap_ptr_at(state_frame en)hp);rewrite EnFrame.
change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite Names. }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as R.
pose proof(message_group_block_rows ready bs pl rows n bo arr tx log (builder buf) msg fence first owns (fun b len Own=>or_introl Own) G)as Gr.
pose proof(message_group_block_rows head bs pl rows n bo arr tx log (builder buf) msg fence first owns (fun b len Own=>or_introl Own) Tables)as Gh.
split.
{ refine(interval_accounts ready head bs pl rows n bo arr tx log (builder buf) msg fence first owns (seed_owned_runtime_tables ready bs tx msg fence first owns G)
(fun b len Own=>or_introl Own) (reached_domain _ _ _ _ R)(Qz797.reached_byte_order _ _ _ _ R) _).
intros a L EndAddr _ _.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
split.
{ intros b0 len x Low Size Fit Inside.
pose proof G as(h0 & _ & _ & _ & _ & _ & Limit & _ & TxRoom & FenceRoom & MsgRoom & HEnd & _).
change(w2n h0<=scratchStart)in Limit.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
unfold contained_word in Inside;rewrite(Older Q x ltac:(lia));apply Old;lia. }
refine(older_caller_links ready head bs pl rows n bo arr tx log (builder buf) Gr Gh hp hp Ptr Ph (N.le_refl _)
(reached_domain _ _ _ _ R)(Qz797.reached_byte_order _ _ _ _ R) _).
intros h a H0 L K;unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(snapshot_older_words input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia) Pu)as(_ & Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
intros ev Act;rewrite(Unique ev Act).
unfold cell_nat;change(gas_cell head child 16)with(gas_cell(state_frame head)child 16);rewrite HFrame.
change(gas_cell(state_frame mid)child 16)with(gas_cell mid child 16);rewrite(quiet_start_height en mid child rec r Me Fr Gap Se Qe Body).
change(gas_cell en child 16)with(gas_cell(state_frame en)child 16);rewrite EnFrame.
change(gas_cell(state_frame u)child 16)with(gas_cell u child 16);rewrite Z,Zero;reflexivity.
Qed.
End Qz35b9.

Module Qz35ba.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz14be Qz1cba Qz29d Qz1427 Qz13e5 Qz3 Qz2f5 Qz14f7 Qz154f Qz1717 Qz436 Qz17 Qz60f Qz19d Qz996 Qz7e Qz32a3 Qz2b73 Qz32b9 Qz322 Qz4b9 Qz1a3 Qz5 Qz1d Qz9ec Qz156d Qz162.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Example tail_ts:keeps_key (strlit "ts") no_fresh_tx process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Example system_accounts:keeps_key (strlit "bal_accounts") after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

(* The parameter of the directory read predicate is instantiated at the
   initial heap and recovered at the transaction actually used by launch. *)
Lemma history_heap_origin_seed {F}(s:state 64 F)bo arr pl rows n bs cell:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
history_read_seed s (fun owner _ _=>heap_ptr_at s owner).
Proof.
intros Prior hp dir H Name.
destruct(heap_read_seed s bo arr pl rows n bs cell Prior hp dir H Name)
as(h & ps & rs & zs & D & _ & _ & Lists).
exists h,ps,rs,zs;split;[exact D|].
split;[intros;exact H|split;[intros;exact H|]].
intros ad I k;exact(resident_list_enlarge s (heap_reads hp) (fun _ _=>heap_ptr_at s hp)
ad _ _ (fun _ _ _=>H) (Lists ad I k)).
Qed.

Theorem history_launch_heap input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail after ->reached process_child_tail after process_launch_tail launch ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
heap_ptr_at sys tx.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail At Ts.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _
(reached_trans _ _ _ _ _ _ Out To))as C.
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "ts") ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ C _ _ Tail) tail_ts At))in Ts.
pose proof Prior as(_ & _ & _ & h & dir & _ & _ & _ & _ & _ & (_ & Account & _) & _).
assert(Name:FLOOKUP(globals after)(strlit "bal_accounts")=Some(ValWord dir)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 accounts_key_preserved) _ _ _ _ C system_accounts Tail));exact Account. }
destruct(history_open_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx dir
(fun owner _ _=>heap_ptr_at sys owner)(history_heap_origin_seed sys bo arr pl rows n bs cell Prior)
D Out To U P Cut Run Prior Cell Tail Ts Name)as(hp & ps & rs & zs & (_ & _ & _ & _ & Index & _) & Read & _).
destruct(directory_index_layout after hp dir ps rs Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
apply(Read dir 88);left;exists ks,ns,ord,pos,cap.
exact(conj Layout(conj End(conj Min(conj Cap(conj Sep (or_introl(conj eq_refl eq_refl))))))).
Qed.

Lemma history_entry_live (start sys:state 64 HostMemory.HostMemory)bs arr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start body sys ->entry_cache start sys bs arr ->
exists ws item,live_cache sys ws item.
Proof.
intros M B Root (hp & ws & item & H & (Low & _) & Cache & _).
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys)
by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Qz996.fresh_tx_site_heap start sys Qz996.fresh_tx_call M B eq_refl Fresh)
as(base & P & _ & Hi & Al).
unfold heap_ptr_at in H;rewrite H in P;injection P as <-.
exists ws,item,hp;refine(conj H(conj Al(conj Hi(conj _ Cache)))).
exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low).
Qed.

(* Take the buffer from the named index in the prior catalog. The
   transaction and floor may come from independent launch witnesses. *)
End Qz35ba.

Module Qz35bb.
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
Import Qz14be Qz1cba Qz13e7 Qz14e7 Qz154f Qzefa Qz50 Qz14e3 Qz5 Qz67b Qz9fd Qz162 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2692 Qz26f2 Qz2b65 Qz14e9 Qzc31.


Import Qz2b8a Qz2b73 Qz2ba7 Qz1550 Qz2b67 Qz2b72.

Import Qz2b96 Qz2b66 Qz1430 Qz19e4 Qz1431.

Import Qz2ba8 Qz2b95 Qz17.

(* The directory witness used by a writer can contain unrelated entries.
   Restrict the earlier witness to actual records before applying the
   writer frame, so the two witnesses need not agree on unused slots. *)
Import Qzc2d.

Lemma area_reads_step {F}(s t:state 64 F)dir bound hp top parts records zones ix:
history_reads_within s dir bound ->
catalog_directory s hp dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->mapped s ->heap_ptr_at t top ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall c l,directory_read_piece s hp dir parts records zones c l \/instance_segments ix c l ->
forall a,contained_word c l a ->memory t a=memory s a) ->
history_reads_within t dir bound.
Proof.
intros(h & ps & rs & zs & Old & Read & Idx & Lists) D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold heap_ptr_at in H,P;rewrite H in P;now injection P).
subst h.
set(req:=necessary_record s hp dir).
pose proof(minimize_directory _ _ _ _ _ _ Old)as Mini.
assert(Seen:history_frozen s dir (w2n hp) ps req zs ix).
{ exists hp;refine(conj Mini(conj _ (conj Name Ready)));split.
- intros c l J;exact(proj2(proj2(directory_piece_bounds _ _ _ _ _ _ Mini c l J))).
- intros r N R c l J;exact(proj2(instance_span s hp r c l R J)). }
assert(W:forall c l,directory_read_piece s hp dir ps req zs c l ->
forall a,contained_word c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l (or_introl(necessary_piece _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(history_frozen_step s t dir _ ps req zs ix hp top Seen M (proj1 D) Ptr Grow Dom Byte A I
ltac:(intros c l [J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))
as(stop & New & _ & _ & After).
exists stop,ps,req,zs;split;[exact New|].
refine(catalog_reads_within_frame s t hp stop dir ps ps req zs bound ix Mini _ W Name I Ready After).
split;[|split;[exact Idx|]].
- intros c l J;exact(Read c l (necessary_piece _ _ _ _ _ _ _ _ _ _ Old J)).
- intros ad J;exact(Lists ad (J _ _ _ Old)).
Qed.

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
Import Qz1cba Qz25ce Qz5dc Qz2f4 Qz1c5 Qz1c6 Qz31a Qz316 Qz5da Qz13c1 Qzf43 Qzf Qz2a3 Qz5dd Qz78e Qz31f Qz7e Qz3259 Qz30f3 Qz40a Qz4b9 Qz1a3 Qz5.
Import Qz2ff Qz13e5 Qz2f5 Qz13e7 Qz2c4 Qz2b72 Qz2e8e Qz14e7 Qz162 Qz67b Qz17 Qz50 Qz4b Qz325a Qz19d Qz14e3 Qz1550 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example directory_checks:
forallb(entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")after_builder_name frame_iteration=true /\
forallb(entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name frame_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz3261 Qz30fd Qz3279 Qz2b73 Qz2ba7 Qz2b67 Qz14be.

Lemma area_reads_same {F}(s t:state 64 F)dir bound:
state_frame t=state_frame s ->history_reads_within s dir bound ->
history_reads_within t dir bound.
Proof.
intros Frame (hp & ps & rs & zs & D & Keep).
exists hp,ps,rs,zs;split;[exact(catalog_directory_same_frame s t hp dir ps rs zs Frame D)|].
change(catalog_reads_within (state_frame t) hp dir ps rs zs bound).
rewrite Frame;exact Keep.
Qed.

Lemma area_reads_head {F}(s:state 64 F)dir bound tx:
history_reads_within s dir (bounded_reads bound tx) ->
history_reads_within s dir bound.
Proof.
intros(h & ps & rs & zs & D & Read & Idx & Lists).
exists h,ps,rs,zs;refine(conj D(conj _ (conj _ _))).
- intros p k J;exact(proj2(Read p k J)).
- intros ix N R p k J;exact(proj2(Idx ix N R p k J)).
- intros ad J k;exact(resident_list_enlarge s _ _ ad _ _ (fun p l (Q:bounded_reads bound tx p l)=>proj2 Q) (Lists ad J k)).
Qed.

(* Retain any fixed read region through the driver, including disjointness
   with the private storage registry. *)
Theorem area_reads_live {F}(Live:state 64 F->Prop)(s:state 64 F)dir bound ceiling lower lo owns:
mapped s ->covered_reads dir lo ceiling owns s ->
history_read_writes Live s dir ceiling lower lo owns ->
history_reads_within s dir bound ->
forall x,live_history Live s x ->enters_loop frame_guard x=true ->lower<clock x ->
history_reads_within x dir bound.
Proof.
intros M Seed Writes Start x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(area_reads_same s (initial_frames s) dir bound eq_refl Start).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Early:lower<clock a)by lia.
pose proof(history_live_limit Live s dir ceiling lower lo owns M Seed Writes a P On Early)as Cover.
destruct(Writes a b Prefix P On Run Again Time La (Lb Again) Cover)
as(hp & parts & records & zones & index & H & Cap & (h & Dir & _ & Name & Ready) & Keep).
assert(h=hp)by(pose proof(proj1 Dir)as T;unfold heap_ptr_at in T,H;rewrite H in T;now injection T).
subst h.
pose proof(path_mapped _ _ _ _ M (buffer_prefix_reached s a Prefix))as Ma.
destruct(history_next_heap a b hp (proj1 Ma) H Cap On Run)as(top & Pt & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct directory_checks as(C & K & I & J).
exact(area_reads_step a b dir bound hp top parts records zones index (IH On Early) Dir Name Ready Ma Pt Grow D B
(run_keeps_key _ _ C (frame_iteration,dec_clock a)(proj1 Ma) K _ _ Run)
(run_keeps_key _ _ I (frame_iteration,dec_clock a)(proj1 Ma) J _ _ Run) Keep).
Qed.
End Qz35bb.

Module Qz35bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz9fd Qz67b Qz162 Qzdb Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qzd6c Qzefa.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz260 Qzd57 Qzdd7.
Import Qz1924 Qz191e Qzf0b Qzd66 Qz1a56.

Import Qzd6b Qz1a7d Qz19a2 Qz30ef Qzd62 Qz15e6 Qz191d.

(* Inner journal targets belong to the same group as the transaction
   tables. In particular every replay keeps the entire message interval. *)
Lemma message_journal_group {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
journal_group x log fence (w2n first-w2n fence).
Proof.
intros Live.
pose proof Live as(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof Lay as(H & Al & Lim & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
refine(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior
(message_table_regions bs pl rows n bo arr tx log builder fence first) fence (w2n first-w2n fence)
(fun _=>False) Live (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))
(or_intror(conj eq_refl eq_refl)) _ ltac:(intros;contradiction) ltac:(intros;contradiction)).
intros rn i h r Name Lt T Ptr Ready No c k Seg.
rewrite N in Name;injection Name as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & E).
destruct(proj1 Group q (in_or_app _ _ _ (or_introl I)))as(R & Apart).
assert(q=r)by exact(reusable_address_unique x hp h q r R Ready E).
subst q;exact(Apart fence (w2n first-w2n fence) c k (or_intror(conj eq_refl eq_refl)) Seg).
Qed.

Lemma history_journal_message {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
storage_head bs pl rows n bo arr tx log buf msg fence first x frames ->
group_pass x y log ->message_warm_order x msg ->message_warm_order y msg.
Proof.
intros (_ & _ & _ & addr & lo & prior & Low & State & Floor & Gap) Pass Warm.
pose proof(message_journal_group x bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first prior State)as Group.
destruct State as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _ & _ & _ & _ & _ & _ & _ & Bounds) & _).
pose proof(proj1(Bounds fence (w2n first-w2n fence) (or_intror(conj eq_refl eq_refl))))as Base.
assert(Below:forall q,heap_ptr_at x q ->w2n fence+(w2n first-w2n fence)<=w2n q).
{ intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
refine(message_warm_order_frame x y msg ltac:(pose proof(w2n_lt first);lia) _ Warm).
intros p I;apply(proj2(Pass fence (w2n first-w2n fence) (fun _=>False) Base ltac:(lia) Below Group)).
unfold contained_word in *;lia.
Qed.
End Qz35bc.

Module Qz35bd.
Import Qz2b73 Qz3279.
Import Qz1175.
Import Qz3264 Qz2c3.
Import Qz327d.
Import Qz314f Qz321f.
Import Qz191e.
Import Qz32a9 Qz2b95.
Import Qz32b0.
Import Qz2b97.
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
Import Qzd6b Qz18a0 Qz1cba Qz1924 Qz21b1 Qz1a59 Qz1a6b Qz26b5 Qzd62 Qz18f8 Qz1735 Qz1733 Qz1c6 Qz22 Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz7e Qz50 Qz2e71 Qz1a7e Qz2e8e Qz30f2 Qz30f4 Qz30ef Qz30f5 Qz2c3 Qz5 Qz1d Qz162 Qz189c.
Import Qz32a8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35bc Qz32bc Qz2e8f Qz3486 Qz32ac Qz19a2 Qz46 Qz67b Qz1c5 Qz19d Qz1a3 Qzc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition enabled_warm_order (head:S) msg high:=
forall x y,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
high+1<clock y ->message_warm_order x msg ->message_warm_order y msg.

Lemma warm_order_prefix (head:S) msg high:
enabled_warm_order head msg high ->message_warm_order head msg ->
forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
high+1<clock x ->message_warm_order x msg.
Proof.
intros Step Warm x Prefix;induction Prefix as[|a b P IH On E];intros Next Cut.
- exact Warm.
- pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock b<=clock a-1)in Bound.
exact(Step a b P On E Next Cut (IH On ltac:(lia))).
Qed.

Lemma terminal_order (head last:S) ret high bs pl rows n bo arr tx log buf msg fence first floor (Live:S->Prop):
mapped head ->creation_journal_bounds bs tx log bo arr floor ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->high+1<=clock last ->
enabled_warm_order head msg high ->message_warm_order head msg ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->high<=clock x ->
live_history Live head x /\caller_table_links x) ->
(forall a,payment_origin Live head a high ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
message_warm_order last msg.
Proof.
intros M Geo Run Cut Steps Warm Ready Storage.
destruct(terminal_root_iteration head last ret (proj1 M) Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Hist & Links).
assert(Age:high+1<=clock x)by lia.
destruct(Storage x (ex_intro _ x(conj Pr(conj On(conj Age(conj eq_refl Hist))))))as(frames & Store).
pose proof(path_mapped _ _ _ _ M(buffer_prefix_reached head x Pr))as Mx.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Frame).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x mid frames Frame Store)as St.
destruct(receipt_history_restore mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mid Geo (caller_table_links_frame x mid Frame Links) St Epi)as(_ & _ & _ & _ & Groups & _).
assert(W:message_warm_order mid msg).
{ change(message_warm_order(state_frame mid)msg);rewrite Frame;exact(warm_order_prefix head msg high Steps Warm x Pr On ltac:(lia)). }
pose proof(history_journal_message mid ep bs pl rows n bo arr tx log buf msg fence first frames St Groups W)as Order.
unfold message_warm_order;rewrite (f_equal(@memory _ _)End:memory last=memory fin),(root_restore_memory ep fin Root);exact Order.
Qed.

Lemma publish_message_order (last tailfin before:S) bs pl rows n bo arr tx log buf msg fence first packet stop:
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame tailfin=state_frame last ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
message_warm_order last msg ->message_warm_order before msg.
Proof.
intros (_ & _ & _ & Write & _) End Room Size Warm.
refine(message_warm_order_frame tailfin before msg ltac:(pose proof(w2n_lt stop);lia) _ _).
- intros a H;apply Write;intros i Small E;subst a;unfold contained_word in H.
rewrite frame_slot_offset in H by(pose proof(w2n_lt stop);lia);lia.
- change(message_warm_order(state_frame tailfin)msg);now rewrite End.
Qed.
End Qz35bd.

Module Qz35be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz1 Qz1bf Qz1c5 Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz1a74 Qz18a4 Qz18a9 Qz5 Qz162 Qzde9 Qz189c Qz13e8.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import Qz2e8f Qz13c1.
Import Qz2b72 Qz3261 Qz14e7 Qz1550 Qz67b Qz9f7 Qz1757 Qz14e3 Qz14be Qz14f3 Qz9fd Qz13e7.
Import Qz30fd.
Import Qz3414 Qz3141.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qz35bd Qz35bc Qz3486 Qz32bc Qz30ef Qz18f8 Qz19a2 Qz1735 Qz2c3 Qz455 Qzd62 Qz341e Qz454 Qz44c Qz1972.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.



Definition warm_child_site (s:state 64 F) lower:=
forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->
L a ->L b ->forall frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->
message_warm_order ep msg ->message_warm_order b msg.

Definition warm_dispatch_site (s:state 64 F) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->
message_warm_order a msg ->message_warm_order b msg.

Theorem enabled_warm_sites (s:state 64 F) high:
let lower:=high+1 in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->
payment_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a high ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
warm_child_site s lower ->warm_dispatch_site s lower ->
enabled_warm_order s msg high.
Proof.
intros lower M Own Room Init Sites Geo Storage Child Other pre y Prefix On0 Iter On Cut Warm.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
pose proof(payment_driver_history bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high M Own Room Init Sites)as Heads.
destruct(Heads pre Prefix On0 ltac:(lia))as(History & Old).
destruct(Heads y (prefix_next s pre y Prefix On0 Iter) On ltac:(lia))as(_ & Next).
assert(Gf:forall x y0,state_frame y0=state_frame x ->G x ->G y0).
{ intros x y0 E (R & W);split;[exact(registered_message_frame x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y0 E W). }
assert(Lf:forall x y0,state_frame y0=state_frame x ->L x ->L y0).
{ intros x y0 E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y0)ev rec);now rewrite E]]]]. }
destruct(frame_loop_enter _ On0)as(w0 & Guard0 & NZ & Pos0).

assert(Above:lower+1+1<=clock pre)by(unfold lower;lia).
pose proof(Lf pre (dec_clock pre) eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ assert(Origin:payment_origin L s mid (lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).

assert(Orig:payment_origin L s mid high)by(exists pre;refine(conj Prefix(conj On0(conj _ (conj Frame History))));lia).
destruct(Storage mid Orig)as(frames & Head).
pose proof(Lf pre mid Frame Old)as LM.
assert(Wmid:message_warm_order mid msg)by(change(message_warm_order(state_frame mid)msg);now rewrite Frame).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(finish_branches_root mid fin Done End)as(ep & _ & Epi & Exit).
destruct(receipt_history_restore mid ep bs pl rows n bo arr tx log buf msg fence first frames floor
Mm Geo (proj2(proj1 LM)) Head Epi)as(_ & _ & _ & _ & Groups & _).
pose proof(history_journal_message mid ep bs pl rows n bo arr tx log buf msg fence first frames Head Groups Wmid)as Wep.
change(message_warm_order fin msg).
destruct Exit as[(_ & Root)|(Kind & Path & Arm)].
* unfold message_warm_order;rewrite(root_restore_memory _ _ Root);exact Wep.
* exact(Child mid fin Site Done End Cut Origin LM (Lf (leave_local (dec_clock pre) fin (strlit "done")) fin eq_refl Next)
frames Head ep Epi Kind Path Arm Wep).
+ set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin L s a (lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
change(message_warm_order out msg).
destruct(classic(priced_stack_at a op))as[Test|No].
* pose proof La as(Ga & ev & rec & Fr & Low & Gap & St).
pose proof(proj1(proj1 Ga))as(hp & os & fs & ws0 & Ptr & _ & Max & _ & _ & _ & Msg & Bound & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).

apply(message_warm_order_frame a out msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros p [_ Hi];apply W;lia.
* assert(Edge0:history_dispatch_edge L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La (Lf (leave_dispatch (dec_clock pre) out pc) out eq_refl Next) Warm).
Qed.
End Driver.
End Qz35be.

Module Qz35bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18a0 Qz1 Qz1bf Qz1c5 Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz1a74 Qz18a4 Qz18a9 Qz5 Qz162 Qzde9 Qz189c Qz13e8.
Import Qz197c Qzf43 Qz2c4 Qzf Qz1c6 Qz45a Qz1c2 Qz457 Qz3c Qzef9 Qz1a3 Qz19d Qz50 Qz4b Qze5 Qzc Qz10.
Import Qz2e8e.
Import Qz2e8f Qz13c1.
Import Qz2b72 Qz3261 Qz14e7 Qz1550 Qz67b Qz9f7 Qz1757 Qz14e3 Qz14be Qz14f3 Qz9fd Qz13e7.
Import SourceSemantics.
Import HostMemory.
Import Qz3415 Qzc2d Qz14e9 Qz18f8 Qz1bae Qz2177 Qz217c Qz2095 Qz1d Qzd2f.
Import Qzdf9 Qz1502 Qz2f5 Qz99a Qz1703 Qz1baa Qz9ec Qz6b7 Qz1c57 Qzc6c.
Import Qz30fd.
Import Qz3414 Qz3141.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.


Import HostMemory.
Import Qz3415 Qzc2d Qz14e9 Qz18f8 Qz1bae Qz2177 Qz217c Qz2095 Qz1d Qzd2f.
Import Qz3416 Qz30e2 Qz20c9 Qz2094 Qz1f55 Qz3024 BBCopy Qz1414 Qz30e8 Qz60f Qz436 Qzd8a Qz22 Qz1bbf.
Import Qz2f8b Qz2ec8 Qz2ec9 Qz1f59 Qzdb Qz1b3c Qz46 Qz2e3 Qz1c41 Qz30e7 Qz2ea3 Qz13ce Qz437 Qz13a3 Qz113c Qz5f Qz62f Qz1b19 Qz20b3.
Import Qz30fd.
Import Qz3414 Qz3141.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz35be Qz19a2 Qz2ea2.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_mutations (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->message_warm_order b msg.

Definition order_memory (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->read_case(w2n op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->message_warm_order b msg.

Theorem order_memory_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n sponge_frontier<=w2n arr+128 ->w2n arr+128<=w2n tx ->
payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_mutations head lower ->
order_memory head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads Write.
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)packet_writers))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)log_bytes))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & _) &
((_ & Full) & Floors & _) & _).
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l & Inv) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Logs:watched_logs(state_frame a)ev rec l)by(rewrite Eq;exact(watched_logs_start pre ev rec tail l Fr Inv)).
pose proof(packet_floor_log pre a ev msg _ (f_equal (@memory 64 _) Eq)
(Floors ev rec tail Chain ev rec (or_introl eq_refl)) (proj2(proj1 Logs)))as After.
pose proof(proj1(payment_dispatch_ranges start a pre (proj1 M) Site Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_intror InLog)))))as Copy.
pose proof(consumer_arenas start pre frame_loop lower M (declaration_base guestAst _ s0 D) U P eq_refl
(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix)) ltac:(lia))as A.
assert(Arena:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Eq).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Bf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _).
change(w2n hp<=scratchStart)in Max.
assert(Storage:frame_log_storage a ev l hp (fun x=>w2n x+8<=w2n msg+176)).
{ change(watched_logs a ev rec l)in Logs.
destruct Logs as((_ & l' & data & n0 & cap & Slot & Vec & Min & High & Pos & Fit & End & _) & _ & Addr).
rewrite Addr in Slot;injection Slot as <-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases (w2n data) scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr (proj1 Vec) Heap);lia. }
destruct(watched_log_footprint start a b ev rec l (w2n op) hp _ Storage M Site Range Fetch
(path_mapped _ _ _ _ M Site) Fr Gap Entry Logs Bf Arena Copy E)as(_ & _ & _ & W & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [_ Hi];exact(W x Hi). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:read_memory_code a(w2n op)).
{ unfold read_memory_code.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(payment_dispatch_ranges start a pre (proj1 M) (reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_introl Ranges)))as(Copy & Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Fst & LimitHp & _) & _) & _) & Stack).
destruct(payment_memory_interval input ctxt s0 k head pre a b lower (w2n op) hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)
as(_ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;lia.
Qed.
Theorem order_from_memory input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start driver s ->
digit_workspace_before start pl ->w2n pl<=w2n arr+128 ->w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
order_memory s lower ->warm_dispatch_site bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros D start M Head Digit Pl KeyEnd (Bl & End & Gap & Arr & Floor) Writers.
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg & _) & _) & Stack).
destruct Reg as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & LimitHp & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(classic(read_arithmetic op))as[Ar|Ar].
{ destruct(arithmetic_interval input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_ & _ & _ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
destruct(ancestor_sparse_dispatch start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia) Call)
as(_ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp (pending_read_byte a op Ar Hash Temp No) Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev & rec & Fr & Small & Space & St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k a D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached frame_dispatch_call a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k a b ev rec kb(block_key_address bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia) ltac:(lia) Call)as(_ & _ & W).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi];apply W;[unfold tload_keep;lia|lia].
Qed.
End Regions.
End Qz35bf.

Module Qz35c0.
Import Qzf0b.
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
Import HostMemory.
Import Qz3417 Qz30fc Qz2e76 Qz30cc.


Import Qz3141.
Import Qzdb Qz436 Qz3418 Qz3419.
Import Qz2f8b Qz18a0 Qz2094 Qz2095 Qzd62 Qz1 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1bf Qz1c5 Qz1c6 Qz2e3 Qzd8a Qz190c Qzf Qz2a3 Qz13a3 Qz2ea9 Qz60f Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3413 Qz2b72 Qz30fd Qz341a Qz2e8f Qz30e8 Qz2e8e Qz2ea6 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz162 Qz189c Qz4b.
Import Qz1ba9 Qz9ec.
Import Qz3024 BBCopy Qz113c.
Import Qz341c Qz3260 Qz30ef.
Import Qz341d Qz2e83 Qz242d Qz302c Qz3031 Qz3033 Qzd6b Qzf0b Qzd57 Qz3060 Qz3143 Qz22 Qz2640.
Import Qz341e Qz455 Qz454 Qz44c Qz2ff Qz17.
Import Qze5 Qz3414 Qz3001.
Import Qz35bf Qz19a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_no_tstore (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->message_warm_order b msg.

Theorem history_tstore_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached Qz1d.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_no_tstore head lower ->
order_mutations bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start Sub Root Key (Bl & End & Gap & Arr & Floor) Heads Sites.
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & _) & _) & _ & _ & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _ & _ & _ & _ & _ & _ & J & Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fm & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros x [Lo Hi].
assert(Mode:journal_word a bs tx log msg fence first x).
{ exists owns,fence,(w2n first-w2n fence).
split;[exact R|split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|split;[right;split;[lia|left;lia]|]]].
unfold contained_word;lia. }
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Entry Fr Space Tables Bl ltac:(lia) J Cap Mode).
Qed.
Definition order_no_self (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->message_warm_order b msg.

Theorem history_self_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached Qz1d.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_no_self head lower ->
order_no_tstore head lower.
Proof.
intros D start U P Sub Root Key (Bl & End & Gap & Arr & Floor) Sponge Query EmptyHead Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16).
{ intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|].
destruct(N.eq_dec(cell_nat a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_ & ev & rec & Fr & Small & Space & St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:active_child head ev)by(unfold active_child;now rewrite <-Gl).
specialize(EmptyHead ev EvH);unfold cell_nat,gas_cell in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) & _ & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables & _).
pose proof(receipt_lookup_indexes a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Tables (proj2(proj1 Live)) ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fm & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr [Low High];change(w2n heap_limit)with scratchStart in Max.
assert(Watch:exists c len,owns c len /\contained_word c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|unfold contained_word;lia]. }
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P (reached_trans _ _ _ _ _ _ Root At) Fetch E ltac:(lia) Entry Fr Space Ix
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Sponge owns R addr ltac:(lia) ltac:(lia) _).
exact Watch.
Qed.
Definition order_no_account (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->message_warm_order b msg.

Theorem history_account_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->

(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
order_no_account head lower ->order_no_self head lower.
Proof.
intros D start U P Root Key (_ & JL & BO & Arr & _) Sub CodeStart Fuel Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60)))as[Kind|Else].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->copy_ready a).
{ intro Code;exact(proj1(payment_dispatch_ranges start a pre CodeStart
(reached_trans _ _ _ _ _ _ Root At) Eq
(Fuel pre Prefix On Cut History a op Eq At Fetch (or_intror(or_introl Code))))). }
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr [Low High];change(w2n heap_limit)with scratchStart in Max.
assert(Watch:exists c len,owns c len /\contained_word c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|unfold contained_word;lia]. }
refine(history_account_cell input ctxt s0 k a b (w2n op) lower root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak
D Kind Copy BufA (reached_trans _ _ _ _ _ _ Root At) U P Sponge Nest Xa Res Handles (proj2 Links) Fetch E ltac:(lia) Order addr ltac:(lia) ltac:(lia) _).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exact Watch]]].
Qed.
End Regions.
End Qz35c0.

Module Qz35c1.
Import Qz21b1.
Import Qzf0b.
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
Import HostMemory.
Import Qz3417 Qz30fc Qz2e76 Qz30cc.


Import Qz3141.
Import Qzdb Qz436 Qz3418 Qz3419.
Import Qz2f8b Qz18a0 Qz2094 Qz2095 Qzd62 Qz1 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1bf Qz1c5 Qz1c6 Qz2e3 Qzd8a Qz190c Qzf Qz2a3 Qz13a3 Qz2ea9 Qz60f Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3413 Qz2b72 Qz30fd Qz341a Qz2e8f Qz30e8 Qz2e8e Qz2ea6 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz162 Qz189c Qz4b.
Import Qz1ba9 Qz9ec.
Import Qz3024 BBCopy Qz113c.
Import Qz341c Qz3260 Qz30ef.
Import Qz341d Qz2e83 Qz242d Qz302c Qz3031 Qz3033 Qzd6b Qzf0b Qzd57 Qz3060 Qz3143 Qz22 Qz2640.
Import Qz341e Qz455 Qz454 Qz44c Qz2ff Qz17.
Import Qze5 Qz3414 Qz3001.
Import Qz35bf Qz19a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz35c0 Qz2e71 Qzd6c Qz67b.

Definition message_record (msg p:word 64)(n:N):=p=msg /\n=176.

Lemma runtime_message_record {F}(s:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
owns fence (w2n first-w2n fence) ->
runtime_tables_owning s bs tx msg fence first (message_record msg).
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds) Own.
pose proof(Bounds _ _ Own)as(Min & _).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k [-> ->];lia]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l [-> ->] P].
pose proof(Ap _ _ c l Own P);unfold segment_apart in *;lia.
Qed.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_no_store (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->message_warm_order b msg.

Theorem warm_store_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
panSem.code start=guest_table ->payment_light_sites start (lower+1) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
order_no_store head lower ->
order_no_account bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key (_ & JL & BO & Arr & _) Query Sub CodeStart Lights Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else.
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85). }
destruct Lights as(_ & _ & _ & _ & _ & Ready & _).
pose proof(history_dispatch_ready start head a b L lower op 85 _ Root
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Ready Edge0 At Fetch No Writer E Yes)as Memory.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:cache_clear_of (message_record msg) a).
{ intros ws0 it H p len [-> ->] c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
refine(history_store_dispatch_region input ctxt s0 k (lower+1) a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames (message_record msg)
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) _ _ (proj2(proj1 Live))
(readable_target_frame bs tx msg fence first pre a ev Eq Target) ltac:(lia) (Memory ev rec Entry Fr Space) BufA Bl _ End Storage
Reg Away ltac:(intros p len0 [-> ->];right;lia) Sponge
(runtime_subset b bs tx msg fence first _ owns (proj1(proj1(proj1 Next))) Sub)
msg 176 addr (conj eq_refl eq_refl) ltac:(lia) WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(dispatch_key_gap input ctxt s0 k a bs tx log D (conj CodeStart (Qz22.declaration_domain _ _ _ D))
(reached_trans _ _ _ _ _ _ Root At) Bs Ts Jname Fit).
Qed.
End Regions.
End Qz35c1.

Module Qz35c2.
Import Qz21b1.
Import Qzf0b.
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
Import HostMemory.
Import Qz3417 Qz30fc Qz2e76 Qz30cc.


Import Qz3141.
Import Qzdb Qz436 Qz3418 Qz3419.
Import Qz2f8b Qz18a0 Qz2094 Qz2095 Qzd62 Qz1 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1bf Qz1c5 Qz1c6 Qz2e3 Qzd8a Qz190c Qzf Qz2a3 Qz13a3 Qz2ea9 Qz60f Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3413 Qz2b72 Qz30fd Qz341a Qz2e8f Qz30e8 Qz2e8e Qz2ea6 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz162 Qz189c Qz4b.
Import Qz1ba9 Qz9ec.
Import Qz3024 BBCopy Qz113c.
Import Qz341c Qz3260 Qz30ef.
Import Qz341d Qz2e83 Qz242d Qz302c Qz3031 Qz3033 Qzd6b Qzf0b Qzd57 Qz3060 Qz3143 Qz22 Qz2640.
Import Qz341e Qz455 Qz454 Qz44c Qz2ff Qz17.
Import Qze5 Qz3414 Qz3001.
Import Qz35bf Qz19a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz35c0 Qz2e71 Qzd6c Qz67b.

Import Qz35c1.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition order_no_load (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->~read_arithmetic op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)packet_writers -> ~List.In(w2n op)log_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->
payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->w2n op<>93 ->w2n op<>71 ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->w2n op<>84 ->message_warm_order b msg.

Theorem warm_load_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
order_no_load head lower ->
order_no_store bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key (_ & JL & BO & Arr & _) Sub Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85.
destruct(N.eq_dec(w2n op)84)as[Yes|No84].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85 No84). }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:payment_origin L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames & Storage).
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:cache_clear_of (message_record msg) a).
{ intros ws0 it H p len [-> ->] c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
exact(history_sload_region input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first tail l aa ak
D (reached_trans _ _ _ _ _ _ Root At) Fetch E Xa Fr Space (proj2 Links) U P ltac:(lia) BufA (proj1 Storage)
(message_record msg) Away ltac:(intros p len0 [-> ->];lia)
(message_record msg) Reg msg 176 addr (conj eq_refl eq_refl) (conj eq_refl eq_refl) ltac:(lia) WordIn).
Qed.
End Regions.
End Qz35c2.

Module Qz35c3.
Import Qz21b1.
Import Qzf0b.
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
Import HostMemory.
Import Qz3417 Qz30fc Qz2e76 Qz30cc.


Import Qz3141.
Import Qzdb Qz436 Qz3418 Qz3419.
Import Qz2f8b Qz18a0 Qz2094 Qz2095 Qzd62 Qz1 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1bf Qz1c5 Qz1c6 Qz2e3 Qzd8a Qz190c Qzf Qz2a3 Qz13a3 Qz2ea9 Qz60f Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3413 Qz2b72 Qz30fd Qz341a Qz2e8f Qz30e8 Qz2e8e Qz2ea6 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz162 Qz189c Qz4b.
Import Qz1ba9 Qz9ec.
Import Qz3024 BBCopy Qz113c.
Import Qz341c Qz3260 Qz30ef.
Import Qz341d Qz2e83 Qz242d Qz302c Qz3031 Qz3033 Qzd6b Qzf0b Qzd57 Qz3060 Qz3143 Qz22 Qz2640.
Import Qz341e Qz455 Qz454 Qz44c Qz2ff Qz17.
Import Qze5 Qz3414 Qz3001.
Import Qz35bf Qz19a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz35c0 Qz2e71 Qzd6c.

Import Qz35c1.
Import Qz2f8b Qz2094 Qz1f55 Qz14e7 Qz13ce Qz1bf Qz1c6 Qze5 Qzd8a Qz190c Qz2ecf Qzf Qz2a3 Qz1911 Qz7e Qz51 Qz35c2 Qz2b72 Qz3414 Qz30fd Qz2e8f Qz2e8e Qz3001 Qz18a4 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz162 Qz189c Qz4b.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Definition warm_launch (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->List.In(w2n op)launch_bytes ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->message_warm_order b msg.

Definition warm_destruct (s:state 64 HostMemory.HostMemory) lower:=
forall a b,reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->
(forall ev,active_child a ev ->0<cell_nat a ev 16) ->
(forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->destruct_fields a ev rec) ->
message_warm_order b msg.

Theorem warm_last_writers input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->payment_light_sites start (lower+1) ->
warm_launch head lower ->warm_destruct head lower ->
order_mutations bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light Launch Destroy.
refine(Qz35c0.history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D Sub Site Key Bounds Active _).
refine(Qz35c0.history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Sub Site Key Bounds Sponge Query Empty Active _).
refine(Qz35c0.history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Code Fuel Active _).
refine(warm_store_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Query Sub Code Light Active Stored _).
refine(warm_load_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower
D U P Site Key Bounds Sub Active Stored _).
destruct Light as(_ & _ & Ready & _).
assert(Heads:forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->banked_buffer_head start x)
by(intros x Past On Cut;exact(proj1(proj1(Active x Past On Cut)))).
intros a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 Operands Diff Excl N85 N84.
assert(N49:w2n op<>49)by tauto.
assert(N63:w2n op<>63)by tauto.
assert(N59:w2n op<>59)by tauto.
assert(N60:w2n op<>60)by tauto.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(history_dispatch_ready start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound (fun ev A=>proj2(Operands ev A)) Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
clear -Writer NotLog N93 N71 N49 N63 N59 N60 N84 N85 No255.
unfold packet_writers in Writer;unfold log_bytes in NotLog;unfold launch_bytes.
cbn[List.In]in Writer,NotLog|-*.
repeat (destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End Regions.
End Qz35c3.

Module Qz35c4.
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
Import HostMemory.
Import Qzd6b Qz18a0 Qz20b8 Qz242d Qz2640 Qzd62 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1c6 Qz2e3 Qzd8a Qz113c Qz1ba9 Qzf Qz2a3 Qz13a3 Qz1c3f Qz2ea9 Qz60f Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3260 Qz2b72 Qz34ec Qz34ed Qz30fd Qz2e8f Qz30e8 Qz2e8e Qz2ecd Qz2ea6 Qz302c Qz30f2 Qz30ef Qz3031 Qz3033 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162 Qz2f1f Qz189c Qz4b.
Import Qz2f8b Qz190c Qz1bf Qz17 Qz3414 Qz2081 Qz1d59 Qz437 Qz22 Qz34f5 Qz2ff.
Import Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz35c3 Qz19a2.
Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Definition warm_paid_creation (s:state 64 HostMemory.HostMemory) lower:=
forall a b (op:word 8),history_dispatch_edge L s a b lower ->
reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(frame_dispatch_call,a)=(None,b) ->
lower<clock b ->payment_origin L s a (lower+1) ->L a ->L b ->message_warm_order a msg ->
(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\0<cell_nat a ev 16) ->
memory_globals a<>memory_globals s ->message_warm_order b msg.

Theorem warm_quiet_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
w2n arr+128<=w2n tx ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
warm_paid_creation head lower ->
warm_launch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Heads Arr Sub Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold launch_bytes in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(warm_links_from_rows a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a lower M (Qz437.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia) _).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|]]].
exists fence,(w2n first-w2n fence);split;[exact(Sub _ _ (or_intror(conj eq_refl eq_refl)))|unfold contained_word;lia].
Qed.
End History.
End Qz35c4.

Module Qz35c5.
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
Import HostMemory.
Import Qz2081 Qz2252 Qz2094 Qz1f55 Qz3 Qz1d59 Qz437 Qz1bf Qz1c5 Qze5 Qz473 Qz22 Qz190c Qz17 Qz457 Qz10 Qz3414 Qz34fd Qz34f6 Qz3001 Qz3238 Qz3005 Qz1181 Qzc Qz2cd Qz5f.
Import Qzd6b Qz18a0 Qz20b8 Qz242d Qz2640 Qzd62 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1c6 Qz2e3 Qzd8a Qz113c Qz1ba9 Qzf Qz2a3 Qz13a3 Qz1c3f Qz2ea9 Qz60f Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3260 Qz2b72 Qz34ec Qz34ed Qz30fd Qz2e8f Qz30e8 Qz2e8e Qz2ecd Qz2ea6 Qz302c Qz30f2 Qz30ef Qz3031 Qz3033 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162 Qz2f1f Qz189c Qz4b.
Import Qz34fe Qz3504 Qz2f7b Qz2083 Qz2fd0 Qz2fcf Qz1a70 Qzdb Qz17c2 Qz2f3f Qzd91.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz3505 Qz35c4 Qz35c1 Qz19a2 Qz34fd.
Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem warm_paid_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start (lower+1) ->saved_pair_words Qz1d.entry_call start (lower+1) ->
reached Qz1d.entry_call start driver head ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
warm_paid_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Sub.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl & Rows) & Child).
destruct(warm_links_from_rows a fl ev aa ak msg Rows Child)as(W1 & W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(cut_dispatch_arenas start a (lower+1) M (Qz437.declaration_base _ _ _ D) U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low & High).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & _ & Launch & _).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(Paid & Cr & Warm & _).
destruct Byte as[Kind|Kind].
{ pose proof(history_paid_fields start head a b L lower op Root (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_ & JL & BO & Arr & _).
exact(history_paid_dispatch_word (message_record msg) msg 176 addr input ctxt s0 k (lower+1) a b (w2n op) ev rec bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D U P Site E ltac:(lia) Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Jname Fields Reg (conj eq_refl eq_refl) WordIn ltac:(lia) ltac:(lia) ltac:(lia)).
}
pose proof(history_creation_ready input ctxt s0 k head a b L lower op D U P Root (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut))) Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_ & JL & BO & Arr & _).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(proj2(proj1 Live) bs tx Bs Ts)as(Fields & TxRows & _).
refine(history_creation_dispatch_word (message_record msg) msg 176 addr root stack tail l input ctxt s0 k (lower+1) a b ev rec bs pl rows n bo arr tx log msg fence first buf (w2n op)
D Reg (conj eq_refl eq_refl) WordIn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fetch U P Site Kind E ltac:(lia) Nest Xa Arena BufA Layout
(readable_target_frame bs tx msg fence first pre a ev Eq Target) Res Ready _ _ Jname Fields TxRows).
- rewrite !load_cell_word;exact(f_equal panSem.Word (proj1 Child)).
- intros h0 P0.
destruct(rebase_child_rows_to_runtime a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite A,(proj1 Child);apply load_cell_word|exact Ra].
Qed.
End History.
End Qz35c5.

Module Qz35c6.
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
Import HostMemory.
Import Qzd6b Qz18a0 Qz20b8 Qz242d Qz2640 Qzd62 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1c6 Qz2e3 Qzd8a Qz113c Qz1ba9 Qzf Qz2a3 Qz13a3 Qz1c3f Qz2ea9 Qz60f Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3260 Qz2b72 Qz34ec Qz34ed Qz30fd Qz2e8f Qz30e8 Qz2e8e Qz2ecd Qz2ea6 Qz302c Qz30f2 Qz30ef Qz3031 Qz3033 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz162 Qz2f1f Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz35c3 Qz35c1 Qz19a2 Qz2e71 Qz21b1 Qzf0b.
Section History.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem warm_destruct_sites input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
receipt_root_query head msg owns ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->

(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
warm_destruct bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Every.
destruct Bounds as(_ & JL & BO & _).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & _) & Targets & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R & Links) & Stack);split.
- split;[exact(registered_message_frame a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eq) R)|].
exact(caller_table_links_frame a pre (eq_sym Eq) Links).
- destruct Stack as(p & r & Fp & Lo & Hi & St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(startup_stack(state_frame pre)p r);now rewrite <-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_ & Sponge & Bl & End & (e & r & aa & ak & _ & _ & _ & Links) & Core & _ & Jname & _).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D (reached_trans _ _ _ _ _ _ Root At) Bs Ts Fit ltac:(lia))as Order.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h & os & fs & ws0 & Ptr & _ & Max & _ & Tf & Fence0 & Mf & Fh & _).
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Missing].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query (proj1(proj1(proj1 Pre)))
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Missing)). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(runtime_message_record a bs tx msg fence first owns R (Sub _ _ (or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:cache_clear_of (message_record msg) a).
{ intros wc it H p len [-> ->] c size Seg.
destruct(proj1 Storage)as(ws1 & other & Gaps & _ & H1 & _).
destruct(live_cache_unique a wc it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(message_warm_order_frame a b msg ltac:(pose proof(w2n_lt first);lia) _ Bound).
intros addr WordIn.
refine(history_destruct_head (message_record msg) msg 176 addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l h
D U P Site Fetch E ltac:(lia) Layout (proj2(proj2(proj2 Links))) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Jname (Fields ev rec Entry Fr Space) Bl End Ca Nest Xa Ptr BufA Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned) Storage
Reg Away (fun p len0 Q=>or_intror Q) (conj eq_refl eq_refl) WordIn ltac:(lia)).
Qed.
End History.
End Qz35c6.

Module Qz35c7.
Import Qzd2f Qz30f2.
Import Qz21b1.
Import Qzf0b.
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
Import HostMemory.
Import Qz3417 Qz30fc Qz2e76 Qz30cc.


Import Qz3141.
Import Qzdb Qz436 Qz3418 Qz3419.
Import Qz2f8b Qz18a0 Qz2094 Qz2095 Qzd62 Qz1 Qz18f8 Qz14e7 Qz13ce Qz1b19 Qz1bf Qz1c5 Qz1c6 Qz2e3 Qzd8a Qz190c Qzf Qz2a3 Qz13a3 Qz2ea9 Qz60f Qz1911 Qz1c30 Qzef9 Qz7e Qz50 Qz51 Qz3413 Qz2b72 Qz30fd Qz341a Qz2e8f Qz30e8 Qz2e8e Qz2ea6 Qz18a4 Qz18a9 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz162 Qz189c Qz4b.
Import Qz1ba9 Qz9ec.
Import Qz3024 BBCopy Qz113c.
Import Qz341c Qz3260 Qz30ef.
Import Qz341d Qz2e83 Qz242d Qz302c Qz3031 Qz3033 Qzd6b Qzf0b Qzd57 Qz3060 Qz3143 Qz22 Qz2640.
Import Qz341e Qz455 Qz454 Qz44c Qz2ff Qz17.
Import Qze5 Qz3414 Qz3001.
Import Qz35bf Qz19a2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz35c0 Qz2e71 Qzd6c.

Import Qz35c1.
Import Qz2f8b Qz2094 Qz1f55 Qz14e7 Qz13ce Qz1bf Qz1c6 Qze5 Qzd8a Qz190c Qz2ecf Qzf Qz2a3 Qz1911 Qz7e Qz51 Qz35c2 Qz2b72 Qz3414 Qz30fd Qz2e8f Qz2e8e Qz3001 Qz18a4 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz162 Qz189c Qz4b.
Import Qz35c3 Qz35c4 Qz35c5 Qz35c6 Qz35be Qz1e18 Qz3238 Qz30ef Qz34ee Qz3416.
Section Regions.

Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.


Theorem warm_all_dispatch input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall p len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall a,payment_origin L head a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
w2n sponge_frontier<=w2n bs ->receipt_root_query head msg owns ->
(forall ev,active_child head ev ->cell_nat head ev 16=0) ->
panSem.code start=guest_table ->payment_meter_origin head lower L ->
(forall x,live_history L head x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) ->
payment_seeds start lower ->mapped start ->digit_workspace_before start pl ->
w2n sponge_frontier<=w2n pl ->w2n pl<=w2n arr+128 ->
warm_dispatch_site bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Every Seeds M Digit Low PL.
destruct(raised_transaction_cut _ _ _ U P)as(Uplus & Pplus).
destruct(Seeds lower (N.le_refl _))as(_ & _ & _ & _ & Light & _).
pose proof Bounds as(_ & _ & _ & Arr & _).
refine(order_from_memory bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M Site Digit PL Key Bounds _).
refine(order_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D M U P Site (N.le_trans _ _ _ Low PL) Arr Fuel Active _).
refine(warm_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light _ _).
- refine(warm_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Active Arr Sub _).
exact(warm_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D Uplus Pplus Site Seeds Bounds Query Key Active Sub).
- exact(warm_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
input ctxt s0 k head lower D U P Site Key Bounds Query Sub Active Every).
Qed.
End Regions.
End Qz35c7.

Module Qz35c8.
Import Qz11d3.
Import Qz3240 Qz11fa Qz170c.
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
Import Qz2f9 Qz1f4f Qz1f4d Qz1f4e Qz3 Qz1 Qz1964 Qz12c7 Qz2bc Qze5 Qz1b09 Qzd8a Qz203b Qz11f8 Qz45b Qz11fc Qz17 Qzed4 Qz1adc Qz945 Qz1adf Qz31f Qz7e Qz30e0 Qz18a4 Qz1b90 Qz5 Qz100d Qz1ae7 Qz1ad9 Qz479 Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzef9 Qz306e Qz3054.
Import extra.
Import SourceSemantics.

Import Qzd6b Qz18a0 Qz1a59 Qzd62 Qz2b2 Qzedb Qz2ea9 Qz3060 Qz18bb Qz9ec Qz6b0.

Import Qz1961 Qz1b38 Qz1b39 Qz1914 Qz1b3a Qz18a4 Qzd6c Qz9fd Qz67b Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz2ff Qz31f Qz100d Qz1 Qz12c7 Qzdb Qze5 Qz4b Qz39b Qz162 Qz3.
Open Scope N_scope.
Import Qz1914 Qz1ad8 Qz72 Qz172 Qzd8a Qz2bc Qz2f5 Qz1b37.
Import Qz1b3e Qz1ae7 Qz1ae6 Qz479 Qz46 Qz2f4 Qz1b3b.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Import Qz3269 Qz2304 Qz150.
Import Qz3240 Qz3268 Qz30fd Qz1a3 Qz4b Qz3241 Qz204d Qz1ea2 Qz2f0 Qz11d3 Qz170c Qz18bb.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma message_success (pre en x z:state 64 HostMemory.HostMemory) child rec parent prev kind message rest site args body ls rt r:
mapped en ->empty_word en ->return_parent pre en child rec parent prev kind message rest ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
Qz7e.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links call ->
(forall ev,active_child x ev ->frame_record ev ->~empty_merge_input call ev ->
history_parent_packet bs tx msg fence first x ev) ->
forall watch,contained_word msg 176 watch ->memory z watch=memory call watch.
Proof.
intros M EmptyEn (_ & _ & _ & _ & _ & _ & Low & Placed & High & Ev & Cur & Slot & _) Cover KeyGap Lex Here Enter call Body End R Packet watch Cell.
assert(Slot0:gas_cell en rec 0=panSem.Word parent)by(unfold gas_cell;rewrite(proj1 WORD_ADD_0);exact Slot).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Lex)EmptyEn).
assert(Args:has_word x(strlit "child")child /\active_child x parent /\site=incorporate_success_call).
{ destruct(finish_incorporate_message_reach en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(finish_incorporate_creation en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot0)Eq)].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child en ds P);exact Ev.
- split;[unfold has_word;rewrite(dispatch_child en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot0)Eq)]. }
destruct Args as(Ch & Actual & ->).
destruct Here as(_ & <-).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") _ body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
assert(Name:has_word call(strlit "child")child).
{ pose proof Enter as(vs & A & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & _).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:lookup_handles x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ exact(preserve_reservations_frame call x bs tx msg fence first eq_refl _
(runtime_table_restriction call bs tx msg fence first owns _ Cover (proj1(proj1 R)))). }
split.
- exact(receipt_lookup_indexes x _ _ _ _ _ _ _ _ _ _ _ _ Rx (caller_table_links_frame call x eq_refl (proj2 R)) KeyGap).
- split.
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp & old & fresh & warm & L).
change(owned_rollback_layout call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Lim & _).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached incorporate_success_call x success call)by exact(reached_child _ _ _ _ _ _ (reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(classic(empty_merge_input call parent))as[Zero|Nonempty].
- change(w2n hp<=scratchStart)in Lim.
pose proof L as(_ & _ & _ & _ & _ & _ & MF & FH & _).
exact(proj2(proj1(empty_registered_merge call z parent rv Mx Actual Placed Zero Body))watch ltac:(unfold contained_word in Cell;lia)).
- refine(history_success_cells bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles (Packet parent Actual Placed Nonempty) L Cover Visit Body watch _).
left;left;left;right;right;left;exact Cell.
Qed.
End Body.
End Qz35c8.

Module Qz35c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd62 Qz3 Qz18f8 Qz1735 Qz17bb Qz191e Qz45b Qz17 Qz2ff Qz945 Qz31f Qz7e Qz323a Qz30fa Qz1a7e Qz18a4 Qz5 Qz67b Qz162 Qz1a2 Qzf3e Qz189c.
Open Scope N_scope.

Import alignment.
Import Qz35bc.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(function_body guestFn_state_restore).

Theorem warm_restore_word root:mapped entry ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->
forall q args s body ls rt r z,reached root entry q s ->calls_here q(strlit "state_restore")args ->
Qz7e.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns /\caller_table_links call ->
forall p,contained_word msg 176 p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time (R & Links) p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_ & address & prior & Live & Floor).
destruct(restore_exit call z _ Ev)as(last & W & _ & ->).
destruct(payment_restore_iterations call last bs pl rows count bo arr tx log buf address msg fence first floor
Ms Links Bounds (rollback_live_p_live call bs pl rows count bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & _ & _ & Pass).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Fit & _) & _).
pose proof(message_journal_group call bs pl rows count bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior Live)as Group.
assert(Below:forall top,heap_ptr_at call top ->w2n fence+(w2n first-w2n fence)<=w2n top).
{ intros top Q;change(heap_ptr_at call hp)in H;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
assert(L:88<=w2n fence)by(pose proof(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx0 & _);lia).
exact(proj2(Pass fence (w2n first-w2n fence) (fun _=>False)L ltac:(lia) Below Group)p
ltac:(unfold contained_word in *;lia)).
Qed.
End Writers.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz12c7 Qz2b2 Qz45b Qz17 Qz1960 Qz1c2f Qz10 Qz945 Qz7e Qz30e0 Qz2020 Qz18a4 Qz1417 Qz5 Qz67b Qzc Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma warm_retdata_word(x z:state 64 F) args body ls rt r watch:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n msg+176 ->empty_word x ->
Qz7e.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z (strlit "set_retdata") args ->
G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold payment_other_finish in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev & Active & Placed & Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _ & TF & FM & _);lia. }
refine(proj2(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(fun a=>a=watch) x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End (proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(Qz1417.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits).
Qed.

End Body.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzd62 Qz454 Qz18f8 Qz12c7 Qzd68 Qz195b Qz17b9 Qz34d Qz2b2 Qz2f0 Qz45b Qz17 Qz2ff Qz31f Qz7e Qz323a Qz323b Qz3239 Qz2e8a Qz2e8b Qz30e0 Qz2e8c Qz18a4 Qz1a3 Qz5 Qz67b Qz100d Qz1d Qz189c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import extra.
Import Qz323c.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.

Theorem warm_non_scratch initial (ep en:state 64 F) lower watch:
mapped initial ->reached Qz1d.entry_call initial child_arm ep ->mapped ep ->
reached child_arm ep Qz34d.finish_body en ->
empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm ->
payment_publications ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm ->
payment_finish_frames en bs tx msg fence first ->
contained_word msg 176 watch ->
history_four_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->
history_other_calls bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All (kid & rec & parent & Active & Cur & Par & Fk & Fp & Creation)
Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+ exact(history_child_restores ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+ exact(warm_restore_word ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
child_arm M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R watch Cell).
- assert(Other:payment_other_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(payment_creation_at_finish en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx) Cur Active Creation Lex Here Enter)as(Ac & Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+ pose proof(entry_reached _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(payment_other_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
initial site x body ls rt f args o y lower M0 (reached_trans _ _ _ _ _ _ Root Hit) Here Time Mx Owned Room
(reached_global_word _ _ _ _ _ At Empty) Enter Body End
(payment_publications_reach ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns child_arm body _ Inside All) Other R).
+ exact(Four site f args x body ls rt o y (finish_other_choices f Pick Kind Diff) Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qz35c9.

Module Qz35ca.
Import Qzf.
Import Qz1f55 Qzf43 Qz1c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd6b Qz18a0 Qzd62 Qz454 Qz455 Qz1 Qz18f8 Qzd68 Qz34d Qz44c Qz191e Qz1c5 Qz45b Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30ec Qz30f6 Qz30fb Qz30f8 Qz30f9 Qz30fd Qz2e8f Qz30e0 Qz30ef Qz3238 Qz18a4 Qz18a9 Qz5 Qz67b Qz189c.
Import Qz30e4 Qz3239 Qz2e8c Qz2f0 Qz2b2 Qz1a3.
Import Qz323c Qz323a Qz323d Qz2e8a Qz323e Qz1d6f Qz1a83 Qz1d Qzd8a.
Import Qz323f Qz31f Qz100d.
Import Qz9ec Qz3240 Qz1964 Qze5.
Open Scope N_scope.
Local Opaque evaluate guest_table.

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
Import Qzd6b Qz18a0 Qz1a6b Qz2304 Qzd62 Qzdb Qz454 Qz455 Qz1 Qz18f8 Qz44f Qz34d Qz44c Qz150 Qz1c5 Qz1c6 Qz2e3 Qz45b Qzf Qz17 Qz2a3 Qz2ff Qz1911 Qz7e Qz50 Qz30f6 Qz3241 Qz30fd Qz324a Qz2e8f Qz30e0 Qz2e8c Qz30e8 Qz2e8e Qz306d Qz30f2 Qz30ef Qz18a4 Qz1a3 Qz5 Qz67b Qz189c.
Import Qz3254 Qz3255 Qz1d Qz436 Qzd68.
Import Qz3256.
Import Qz3248 Qz2ea8 Qz1b90 Qz1b0a Qze5.
Import Qz2e8a Qz2463 Qz9ff Qz1a59 Qzf0b Qz4b Qzde9 Qzd8a Qz3.
Import Qz3253.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.

Import Qz3241 Qz35c8 Qz35c9 Qz35bc Qz35be Qz19a2.
Section Driver.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let L:=fun s=>G s /\driver_stack_placed s.

Theorem warm_finish_arm start s lower sel:
mapped start ->reached Qz1d.entry_call start driver s ->
(forall a,reached driver s frame_finish_select a ->creation_journal_names a log ->
payment_publications a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns frame_finish_select) ->
base_addr start=n2w sourceBase ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
(forall en,reached driver s Qz34d.finish_body en ->creation_journal_names en log ->
forall p,contained_word msg 176 p ->
history_code_accounts Qz34d.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
mapped s ->w2n msg+176<=w2n packet ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) packet stop b len ->owns b len) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall a,payment_origin L s a lower ->exists frames,storage_head bs pl rows n bo arr tx log buf msg fence first a frames) ->
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start s lower sel ->
finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel ->
(forall x,live_history L s x ->enters_loop frame_guard x=true ->lower+1<=clock x ->
covered_reads dir (w2n arr+128) (w2n tx) sel x) ->
warm_child_site bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M0 Root Publish Addr Sponge Floor0 Arr Words M Room KeyBound Cover Bounds Storage Input Body Reads
a b At Done E Cut Origin (Ga & Sa) Live frames Head ep Epi Kind Path Arm Warm.
pose proof(proj1(proj1 Ga))as(h0 & os & fs & ws0 & Ptr & _ & Max & BL & TF & FM & MF & FH & _).
pose proof Bounds as(_ & _ & _ & ArrTx & _).
assert(Read:covered_reads dir (w2n arr+128) (w2n tx) sel a).
{ destruct Origin as(pre & Past & On & Tick & Same & Hist).
exact(covered_same _ _ _ _ pre a Same (Reads pre Hist On ltac:(lia))). }
refine(message_warm_order_frame ep b msg ltac:(pose proof(w2n_lt first);lia) _ Warm).
intros p Cell.
assert(Own:owns fence (w2n first-w2n fence))by exact(Cover _ _ (or_introl(or_intror(conj eq_refl eq_refl)))).
assert(WordIn:contained_word fence (w2n first-w2n fence) p)by(unfold contained_word in *;lia).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:payment_origin L s a lower).
{ destruct Origin as(pre & Prefix & On & StrongCut & Eq & History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
pose proof(covered_limit _ _ _ _ _ Read)as Keep.
destruct(history_epilogue_links a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds (proj2 Ga) Head Epi)
as(Links & Protected & Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_ & _ & _ & address & lo & prior & Low & State & Floor & Gap).
assert(Active:floored_live a bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low (Floor tab R))]. }
exact(history_epilogue_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma (proj2 Ga) Bounds Head Epi
(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep
(fun b len K=>Cover b len(or_introl K))
(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma (proj2 Ga) Bounds Active (proj2(proj1 Ga)) Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia) Here (conj Ga Sa) ep Epi Kind Arm Ge Read)as((pre & _ & _ & _ & Same & Bank & Seed) & Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Max1 & _ & Tx & Fence & Msg & Fit & _).
change(w2n hp<=scratchStart)in Max1;unfold contained_word in Cell;lia. }
refine(history_child_word ep b p lower (mapped_preserved _ _ _ _ Epi Ma) ltac:(lia) Arm ltac:(lia) _).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(registered_message_frame ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry (proj1 Ge))|
exact(caller_table_links_frame ep en Entry (proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers & Stack).
split;[|exact Stack].
pose proof(payment_finish_head start pre a ep en bs tx msg fence first (proj1 Ma) Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_ & _ & _ & _ & _ & _ & _ & Empty & _);exact Empty).
refine(history_finish_effects bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p
(path_mapped _ _ _ _ Ma ToEn) (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:history_restore_inputs ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child_arm).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(history_epilogue_start bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma (proj2 Ga) Bounds Head (proj2(proj1 Ga)) Keep Epi)as Seed0.
pose proof Sa as(ev & rec & Fr & _ & _ & Act & _).
assert(Ae:active_child ep ev).
{ unfold active_child;rewrite (proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first ep call floor
(mapped_preserved _ _ _ _ Epi Ma) Bounds Seed0
(operand_heap_frame ep site call eq_refl (@child_restore_prefix HostMemory.HostMemory ep ev q site args (mapped_preserved _ _ _ _ Epi Ma) Ae Fr Hit Here0))). }
assert(Names:creation_journal_names a log).
{ destruct Head as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ &
(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _) & _).
exact(conj J Cap). }
pose proof(payment_publications_reach a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
frame_finish_select child_arm ep Path (Publish a At Names))as All.
refine(warm_non_scratch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower p M0 (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Path))
(mapped_preserved _ _ _ _ Epi Ma) HereEn (reached_global_word _ _ _ _ _ ToEn Empty)
(Cover _ _ (or_intror(conj eq_refl eq_refl))) Room Cover Bounds Restore All Frames Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(lreach_reached _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(warm_retdata_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room
ltac:(unfold contained_word in Cell;lia) (reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToEn Reach) Empty)
Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+ exact(history_access_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o fence (w2n first-w2n fence) p Mx Own WordIn Below Enter Eval End Other Reg).
+ destruct(Body a b At Done E Cut Here (conj Ga Sa) ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success & Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")
by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
* assert(Create:history_creation_word bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower p).
{ refine(history_creation_from_code en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p
(path_mapped _ _ _ _ Ma ToEn) (Cover _ _ (or_intror(conj eq_refl eq_refl))) Room
ltac:(unfold contained_word in Cell;lia) _).
refine(history_set_code_word start en lower Qz34d.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At ToEn))
Sponge Floor0 Arr ltac:(unfold contained_word in Cell;lia) (ex_intro _ fence(ex_intro _ _(conj Own WordIn))) Cover _).
intros wide Sub.
pose proof(creation_journal_reached frame_finish_select a _ en log (proj1 Ma) ltac:(split;reflexivity) ToEn Names)as Je.
refine(history_code_updates Qz34d.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p (path_mapped _ _ _ _ Ma ToEn) (fun u l I=>Sub u l(Cover u l I)) Bounds Je
ltac:(split;reflexivity) Room fence _ (Sub _ _ Own) ltac:(lia) WordIn _).
intros more Next.
exact(Words en (reached_trans _ _ _ _ _ _ At ToEn) Je p Cell more (fun u l I=>Next u l(Sub u l I))). }
exact(Create site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
* pose proof(epilogue_trans pre a en(epilogue_frame pre a Same)
(epilogue_trans a ep en Protected(epilogue_frame ep en Entry)))as High.
destruct(selected_parent start pre ep en Bank Kind Entry High)
as(child & rec & parent & prev & tag & pm & rest & Chain).
refine(message_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
pre en x y child rec parent prev tag pm rest site args body ls rt o
(path_mapped _ _ _ _ Ma ToEn) (reached_global_word _ _ _ _ _ ToEn Empty) Chain
(fun u l I=>Cover u l(or_introl I)) ltac:(lia) Lex AtX Enter Eval End Reg _ p Cell).
exact(Success site args x body ls rt o y Lex AtX Enter Eval End Ty Reg).
Qed.
End Driver.
End Qz35ca.

Module Qz35cb.
Import Qz348a.
Import Qz35bb.
Import Qz3263.
Import Qz348e.
Import Qz348f Qz3257.
Import Qz30e0 Qz2e8d.
Import Qz3274.
Import Qz3273 Qz9ff.
Import Qz326a.
Import Qz3277.
Import Qzefa.
Import Qz3490.
Import Qz2b73 Qz3279.
Import Qz1175.
Import Qz3492 Qz3498 Qz21b1 Qz1444 Qz34cd.
Import Qz327d.
Import Qz34dd.
Import Qz34dc Qz34db Qz34ce Qz34cf.
Import Qz314f.
Import Qz2b93.
Import Qz30f3 Qz32a5.
Import Qz34e0 Qz3237.
Import Qz34df.
Import Qz34da.
Import Qz34d9 Qz40a.
Import Qz34d7.
Import Qz34d6.
Import Qz34d5.
Import Qz34d3 Qz34d4.
Import Qz34d2.
Import Qz3142 Qz34e1 Qz194f.
Import Qz32ac.
Import Qz32a9 Qz2b95.
Import Qz32ad.
Import Qz32b0.
Import Qz34e2 Qz13e5.
Import Qz2b97.
Import Qz2b8a.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz1a59 Qz2640 Qz1f57 Qz29d Qzd62 Qzf0a Qz3 Qz1 Qz18f8 Qz14f7 Qz13d3 Qz436 Qz1c6 Qzd8a Qz22 Qzf43 Qzf Qz17 Qz2a3 Qz2c4 Qz2ff Qz60f Qz1911 Qzd8e Qz7e Qz2e71 Qz32a3 Qz3275 Qz3486 Qz32e2 Qz32e7 Qz2e8f Qz2e8e Qz3021 Qz3238 Qz3031 Qz3033 Qz2d9a Qz18a4 Qz1e18 Qz322 Qz4b9 Qz463 Qz1a3 Qzf0b Qz5 Qzd2f Qz1d Qz2cd Qz9ec Qz5f5 Qz189c.
Import Qz26f0 Qz30d3 Qz3487 Qz30e3 Qz30e4 Qzd68 Qz1830.
Import Qz3024 Qzd6c.
Import Qz30ef.
Import Qz3453 Qz1c5.
Import Qz34e5 Qz3261 Qz2b72 Qz4b.
Import Qz3418 Qz3415 Qz3416 Qz3417.
Import Qz14e7 Qz9fd Qz30fd Qz30fc Qz19a2 Qz67e.
Import Qz341a Qz34e6.
Import Qz3260.
Import Qz32a6.
Import Qz3241.
Import Qz2e8a.
Import Qz34eb Qz3257 Qz30f2.
Import Qz3454 Qz3256 Qz67b Qz34d.
Import Qz3456.
Import Qz34ee Qz34ed.
Import Qz34f6.
Import Qz34fe.
Import Qz3505.
Import Qz2b96 Qz32bb Qz3263 Qz325a.
Import Qz32e6 Qzc31 Qz162.
Import Qz32a8.
Open Scope N_scope.
Import Qz2ba8 Qz2ba7 Qz32ba Qz2b73 Qz32dc.
Local Opaque evaluate guest_table guestAst.

Import Qz3310 Qz32e8 Qz30e8 Qz3278 Qz3313 Qz3507.
Import Qz3314.
Import Qz32a4 Qz1cba.
(* The driver needs the lower bound on each watched segment.
   A block-storage lookup is just one way to establish it. *)
Definition high_target_words (sys start finish:state 64 HostMemory.HostMemory) bs tx arr :=
forall q,target_clear sys bs tx arr q ->
forall c len,instance_segments q c len ->w2n arr+128<=w2n c ->
forall a,contained_word c len a ->memory finish a=memory start a.

Import Qz18a3 Qz18a9 Qz1757 Qz2e8f Qz155e Qz46 Qzf0b Qz50 Qz162 Qz17.

Lemma payment_packet_published (last tailfin before:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation (stop:word 64) owns:
mapped last ->state_frame tailfin=state_frame last ->
w2n msg+176<=w2n reservation ->w2n reservation+96<=w2n stop ->
owns reservation (w2n stop-w2n reservation) ->
registered_heap last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation (w2n stop-w2n reservation) ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop ->
runtime_registered_packet before bs pl rows n bo arr tx log buf ws dir floor reservation (w2n stop-w2n reservation).
Proof.
intros M End Room Size Owned R (_ & Dom & Byte & Write & Keys).
destruct(registered_message_frame last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End R)as(Tables & Packet).
pose proof Tables as(hp & _ & _ & _ & H & _).
assert(Mt:mapped tailfin)by(change(mapped(state_frame tailfin));now rewrite End).
refine(packet_edits_keep_registration tailfin before bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first
owns reservation (w2n stop-w2n reservation) Mt Packet H _ (N.le_refl _) Tables Owned Room _ _ Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Outside;apply Write;intros i Small E;subst a.
rewrite frame_slot_offset in Outside by(pose proof(w2n_lt stop);lia);lia.
Qed.

Import Qz35bd Qz35be Qz35c7 Qz35ca.
End Qz35cb.

Module Qz35cc.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz7e.
Import Qz39b Qz67b Qz67d Qz6af Qz681 Qz186 Qz141d Qz141b.
Import Qz15e7 Qz15ea Qz15eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz15ec Qz10a8 Qz10a9 Qz15f7 Qz164a.

(* Keep list headers and their data, dropping the prior output packet.
   A 96-byte packet is neither a 24-byte header nor a multiple of 40. *)
Definition rebound_regions (R:word 64->N->Prop) (packet:word 64) b len:=
(R b len /\ len<>96) \/ (b=packet /\ len=96).

Lemma storage_packet_rebind {F}(s t:state 64 F) hp top R old packet:
storage_regions_inv s hp R old ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
heap_ptr_at t top ->aligned 3 top ->w2n top<=w2n heap_limit ->
(forall l,R l 24 ->forall a,contained_word l 24 a ->memory t a=memory s a) ->
storage_regions_inv t top (rebound_regions R packet) packet.
Proof.
intros (Below & Data & Apart & Formed & Old & _) New Fit Ptr Al Lim Keep.
assert(Low:88<=w2n packet)by(destruct(Below old 96 Old)as(L & _ & H);lia).
assert(Word:w2n top<dimword 64)by apply w2n_lt.
assert(Lists:forall l,R l 24 ->exists d u c,separated_builder_list t packet l d u c 40 /\R d(c*40)).
{ intros l Hl.
destruct(Formed l Hl)as(d & u & c & List).
pose proof(Data l d u c Hl List)as Hd.
destruct(Below l 24 Hl)as(_ & _ & L).
destruct(Below d _ Hd)as(_ & _ & B).
destruct(sep_list_kept s t old l d u c ltac:(lia)
(fun i I=>Keep l Hl _ (header_contained l i I ltac:(lia))) List)as(V & U & C & W & Gap & _).
exists d,u,c;split;[|exact Hd].
refine(conj V(conj U(conj C(conj W(conj Gap _))))).
unfold separate_from_output;lia. }
unfold storage_regions_inv.
refine(conj _ (conj _ (conj _ (conj _ _)))).
- intros b len [(H & _)|(-> & ->)];[destruct(Below b len H)as(A & B & C)|];lia.
- intros l d u c [(H & _)|(_ & Bad)] List;[|discriminate].
destruct(Lists l H)as(base & used & slots & (V & _) & D).
destruct List as(V0 & _ & _ & _ & _ & _ & _ & Width).
destruct(Below base _ D)as(_ & _ & End).
pose proof(w2n_lt heap_limit)as Max.
destruct(vector_words_unique t l base used slots d u c V V0 ltac:(lia) ltac:(lia))as(-> & ->).
left;split;[exact D|lia].
- intros b k c j [(B & _)|(-> & ->)] [(C & _)|(-> & ->)].
+ exact(Apart b k c j B C).
+ right;left;destruct(Below b k B)as(_ & _ & L);lia.
+ right;right;destruct(Below c j C)as(_ & _ & L);lia.
+ left;auto.
- intros l [(H & _)|(_ & Bad)];[|discriminate].
destruct(Lists l H)as(d & u & c & List & _);exists d,u,c;exact List.
- exact(conj(or_intror(conj eq_refl eq_refl))(conj Ptr(conj Al Lim))).
Qed.
End Qz35cc.

Module Qz35cd.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz7e.
Import Qz39b Qz67b Qz67d Qz6af Qz681 Qz186 Qz141d Qz141b.
Import Qz15e7 Qz15ea Qz15eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz15ec Qz10a8 Qz10a9 Qz15f7 Qz164a.


Import Qz35cc Qz15f0 Qze55 Qz9fd.

(* The directory can point to storage records whose tables and vector
   headers survive the two system calls. Use just those cells as a frame. *)
Definition registry_cells (rows:word 64->table_instance->Prop) (R:word 64->N->Prop) (a:word 64):=
(exists l,R l 24 /\contained_word l 24 a) \/
(exists ad r,rows ad r /\(a=ad \/exists c k,instance_segments r c k /\contained_word c k a)).

Theorem rebind_registry {F}(s t:state 64 F) hp top rows R old packet (X:word 64->N->Prop):
group_builder_inv s hp rows R old ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
heap_ptr_at t top ->aligned 3 top ->w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,registry_cells rows R a ->memory t a=memory s a) ->
x_separated X top rows (rebound_regions R packet) ->
xgroup_inv X t t top rows (rebound_regions R packet) packet.
Proof.
intros ((Rows & Pairs) & Regions) New Fit Ptr Al Lim Dom Byte Keep Sep.
refine(conj (conj _ (conj Sep _)) _).
- assert(Old:group_state t hp rows R).
{ split;[|exact Pairs].
intros ad r H.
destruct(Rows ad r H)as(Name & In & (Width & Row & Apart & Owned) & Rest).
assert(Same:forall c k a,instance_segments r c k ->contained_word c k a ->memory t a=memory s a).
{ intros c k a Part Cell;apply Keep;right;exists ad,r;split;[exact H|right;exists c,k;auto]. }
split;[rewrite Keep;[exact Name|right;exists ad,r;auto]|].
split;[now rewrite Dom|split;[|exact Rest]].
exact(conj Width(conj(truncate_row_segments s t hp r Row Dom Byte Same)
(conj Apart(owned_terminal_segments s t hp r _ _ Row Dom Same Owned)))). }
refine(group_state_step t t hp top rows R _ Old ltac:(lia) eq_refl eq_refl (fun a _ _=>eq_refl) _ _).
+ intros b len [(H & _)|(-> & _)];auto.
+ intros l H;left;split;[exact H|discriminate].
- intros b len a H W;reflexivity.
- refine(storage_packet_rebind s t hp top R old packet Regions New Fit Ptr Al Lim _).
intros l H a Cell;apply Keep;left;exists l;auto.
Qed.
End Qz35cd.

Module Qz35ce.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz7e.
Import Qz39b Qz67b Qz67d Qz6af Qz681 Qz186 Qz141d Qz141b.
Import Qz15e7 Qz15ea Qz15eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz15ec Qz10a8 Qz10a9 Qz15f7 Qz164a.


Import Qz35cc Qz15f0 Qze55 Qz9fd.


Import Qz35cd Qz1967 Qzf0b Qz211a Qz11fa Qzd6c Qzc30 Qz9f7 Qz67b Qz15e7.
Import lemmas.
Import ListNotations.

Definition registry_segments (rows:word 64->table_instance->Prop) (R:word 64->N->Prop) p len :=
(R p len /\len<>96) \/
exists ad r,rows ad r /\((p=ad /\len=24) \/instance_segments r p len).

Lemma registry_cell_segment rows R a:
registry_cells rows R a ->exists p len,registry_segments rows R p len /\contained_word p len a.
Proof.
intros[(l & H & C)|(ad & r & H & [->|(p & len & Part & C)])].
- exists l,24;split;[left;split;[exact H|discriminate]|exact C].
- exists ad,24;split;[right;exists ad,r;auto|unfold contained_word;lia].
- exists p,len;split;[right;exists ad,r;auto|exact C].
Qed.

Lemma registry_span {F} X (origin s:state 64 F) hp rows R out:
xgroup_inv X origin s hp rows R out ->
forall p len,registry_segments rows R p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->segment_apart c k p len.
Proof.
intros(((Rows & _) & Sep & _) & Below & _) p len [(H & Ne)|(ad & r & H & Case)].
- destruct(Below p len H)as(A & B & C);refine(conj A(conj B(conj C _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & Clear & _);exact(Clear p len H).
- destruct(Rows ad r H)as(_ & _ & (_ & Tr & _) & _ & A & End).
destruct Case as[(-> & ->)|Part].
+ refine(conj A(conj (N.le_refl _) (conj End _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & _ & Clear);exact(proj2(Clear ad r H)).
+ destruct(row_segment_bounds s hp r p len Tr Part)as(L & W & B).
refine(conj L(conj W(conj B _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & _ & Clear);exact(proj1(Clear ad r H)p len Part).
Qed.

(* Word coverage suffices even for an unaligned intersection. *)
Lemma covered_segment_clear (p c:word 64) len k:
8<=len ->0<k ->
(forall a,contained_word p len a ->segment_apart a 8 c k) ->
segment_apart p len c k.
Proof.
unfold contained_word,segment_apart;intros W K Clear.
destruct(N.le_gt_cases (w2n c)(w2n p)).
- specialize(Clear p ltac:(lia));lia.
- set(i:=N.min (w2n c)(w2n p+len-8)).
assert(E:w2n(n2w i:word 64)=i).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt c);lia]. }
specialize(Clear (n2w i) ltac:(rewrite E;unfold i;lia)).
rewrite E in Clear;unfold i in Clear;lia.
Qed.

Import Qz14e6 Qz19d0 Qz1429 Qz164e.

Definition scan_private {F}(s:state 64 F) hp tab rows R X p len :=
registry_segments rows R p len \/
directory_table_piece s hp tab 20 24 (prot_regions rows R X) p len.

Lemma scan_private_span {F} X (origin s:state 64 F) hp rows R out tab:
xgroup_inv X origin s hp rows R out ->
accounts_inv s hp tab rows R X ->
forall p len,scan_private s hp tab rows R X p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->segment_apart c k p len.
Proof.
intros Group (_ & Floor & Accounts) p len [J|J];assert(88<=sourceBase)by(vm_compute;discriminate).
- exact(registry_span X origin s hp rows R out Group p len J).
- assert(Away:forall c k,X c k ->segment_apart c k p len).
{ intros c k O;destruct(account_table_piece_apart s hp tab (prot_regions rows R X) (acc_vals rows)
(prot_regions rows R X) p len c k Accounts J (or_intror(or_introl O)));[now right|now left]. }
destruct J as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
pose proof(Qz1429.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End p len Piece)as Fit.
destruct Layout as((Tn & No & _) & Tk & Kn & _).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat split;try assumption;lia.
Qed.

Lemma scan_private_runtime {F} X (origin s:state 64 F) hp rows R out tab bs tx msg fence first owns:
xgroup_inv X origin s hp rows R out ->
accounts_inv s hp tab rows R X ->
runtime_tables_owning s bs tx msg fence first owns ->
covers_runtime_lookup s bs tx msg owns X ->
runtime_tables_owning s bs tx msg fence first (scan_private s hp tab rows R X).
Proof.
intros Group Accounts (h & old & fresh & warm & Ptr & A & Lim & BL & TL & MF & Ff & Fh & B & T & O & F0 & W & G & ND & _) Cover.
pose proof Group as(_ & _ & _ & _ & _ & _ & H & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros p len J;destruct(scan_private_span X origin s hp rows R out tab Group Accounts p len J)as(L & K & U & _);auto]].
split;[|exact(proj2 G)].
intros r I;pose proof(proj1(proj1 G r I))as Ready;split;[exact Ready|].
intros c k p len J Part.
destruct(scan_private_span X origin s hp rows R out tab Group Accounts c k J)as(_ & Width & _ & Away).
assert(Wide:8<=len).
{ destruct Ready as(_ & _ & Stride & _).
destruct Part as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];nia. }
assert(Disjoint:segment_apart p len c k).
{ apply covered_segment_clear;[exact Wide|lia|].
intros a Cell.
destruct(Cover hp old fresh warm Ptr O F0 W G a
(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ p(ex_intro _ len(conj I(conj Part Cell)))))))))
as(b & n & D & Fit).
specialize(Away b n D);unfold contained_word in Fit;unfold segment_apart in *;lia. }
unfold segment_apart in *;tauto.
Qed.

Definition avoids_scan (P:word 64->N->Prop) (c:word 64) k:=
forall p n,P p n ->segment_apart c k p n.
End Qz35ce.

Module Qz35cf.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz7e.
Import Qz39b Qz67b Qz67d Qz6af Qz681 Qz186 Qz141d Qz141b.
Import Qz15e7 Qz15ea Qz15eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz15ec Qz10a8 Qz10a9 Qz15f7 Qz164a.


Import Qz35cc Qz15f0 Qze55 Qz9fd.


Import Qz35cd Qz19d1 Qz14ef Qz14be Qz14f3.

(* An old reservation may be sliced. New allocations only need to
   start above the earlier heap and miss the new output packet. *)
Definition registry_reservations (old X:word 64->N->Prop) (hp top packet:word 64):=
forall b n,X b n ->
88<=w2n b /\24<=n /\w2n b+n<=w2n top /\segment_apart b n packet 96 /\
(w2n hp<=w2n b \/exists c k,old c k /\w2n c<=w2n b /\w2n b+n<=w2n c+k).

Import Qz35ce.
Lemma registry_rebind_separated {F}(origin s:state 64 F) old hp top rows R out packet X (dir:word 64):
xgroup_inv old origin s hp rows R out ->registry_reservations (avoids_scan(scan_private s hp dir rows R old)) X hp top packet ->
x_separated X top rows (rebound_regions R packet).
Proof.
intros (((Rows & _) & Sep & _) & Below & _) Reserve b n Own.
destruct(Reserve b n Own)as(L & Size & Hi & Packet & Class).
refine(conj L(conj Size(conj Hi _))).
destruct Class as[New|(c & k & Prior & Lo & End)].
- split.
+ intros p len [(H & _)|(-> & ->)];[|exact Packet].
right;destruct(Below p len H)as(_ & _ & Bound);lia.
+ intros ad r H.
destruct(Rows ad r H)as(_ & _ & (_ & Row & _) & _ & _ & Bound).
split;[|right;lia].
intros p len Part;right;pose proof(row_segments_below s hp r p len Row Part);lia.
- split.
+ intros p len [(H & Ne)|(-> & ->)];[|exact Packet].
specialize(Prior p len (or_introl(or_introl(conj H Ne))));unfold segment_apart in *;lia.
+ intros ad r H;split.
* intros p len Part;specialize(Prior p len (or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_intror Part))))))).
unfold segment_apart in *;lia.
* specialize(Prior ad 24 (or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_introl(conj eq_refl eq_refl)))))))).
unfold segment_apart in *;lia.
Qed.

Lemma registry_rebind_private {F}(origin s:state 64 F) old hp rows R out packet
records zones records0 zones0:
xgroup_inv old origin s hp rows R out ->
private_storage_apart rows R records0 zones0 ->
(forall ad,records ad ->records0 ad \/w2n hp<=w2n ad) ->
(forall b len,catalog_regions records zones b len ->catalog_regions records0 zones0 b len \/w2n hp<=w2n b) ->
outside_catalog records zones packet 96 ->
private_storage_apart rows (rebound_regions R packet) records zones.
Proof.
intros (((Rows & _) & _) & Below & _) Private Ads Zones (Packet & Apart) c k Piece.
assert(Old:R c k \/(exists ad r,rows ad r /\instance_segments r c k) \/ (c=packet /\k=96)).
{ destruct Piece as[[(H & _)|Same]|Seg];auto. }
destruct Old as[H|[H|(-> & ->)]].
- destruct(Private c k (or_introl H))as(A & Z).
destruct(Below c k H)as(_ & _ & End).
split.
+ intros ad R0;destruct(Ads ad R0)as[K|K];[exact(A ad K)|right;lia].
+ intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- destruct(Private c k (or_intror H))as(A & Z).
destruct H as(ad & r & Member & Seg).
destruct(Rows ad r Member)as(_ & _ & (_ & Row & _) & _).
pose proof(row_segments_below s hp r c k Row Seg)as End.
split.
+ intros a R0;destruct(Ads a R0)as[K|K];[exact(A a K)|right;lia].
+ intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- split;[exact Packet|].
intros b len (ad & i & Key & Zone);exact(Apart ad i b len Key Zone).
Qed.
End Qz35cf.

Module Qz35d0.
Import Qz67b Qz164a Qz1a11.
Import Qz191e.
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
Import Qz3499 Qz2b8a Qz32a9 Qz1cba Qz30f3 Qz14e6 Qz154f Qz14e7 Qz164f Qz19d5 Qz19d0 Qz164e Qz164b Qz9fd Qz162 Qz7e Qz50.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz35cc Qz35cf Qz1429 Qz35ce.

Lemma accounts_rebind (s t:S) hp top dir registry R old packet X:
accounts_inv s hp dir registry R old ->
registry_reservations (avoids_scan(scan_private s hp dir registry R old)) X hp top packet ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->
(forall c k,directory_table_piece s hp dir 20 24 (prot_regions registry R old) c k ->
forall a,contained_word c k a ->memory t a=memory s a) ->
accounts_inv t top dir registry (rebound_regions R packet) X.
Proof.
intros(_ & Low & A) Reserve New Fit Dom Byte Name Keep.
destruct(accounts_at_intro _ _ _ _ _ A)as(ks & ns & ord & half & AT).
refine(conj Name(conj Low (accounts_at_elim _ _ _ _ _ ks ns ord half _))).
refine(accounts_at_frame s t hp top dir _ _ _ _ ks ns ord half AT ltac:(lia) Dom Byte _ _ (fun _ V=>V)).
- intros c k a Part Word.
exact(Keep c k (accounts_at_table_piece s hp dir _ _ ks ns ord half c k AT Part) a Word).
- apply separated_from_parts;intros p len Own c k Seg.
pose proof(accounts_at_table_piece s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
assert(End:w2n c+k<=w2n hp).
{ destruct Piece as(keys & nodes & order & pos & cap & Layout & Bound & _ & _ & _ & Part).
exact(table_segments_fit s _ _ _ _ _ _ _ _ hp Layout Bound c k Part). }
destruct Own as[[(Private & _)|(-> & ->)]|[Held|Member]].
+ exact(account_table_piece_apart _ _ _ _ _ _ _ _ _ _ A Piece (or_introl Private)).
+ left;lia.
+ destruct(Reserve p len Held)as(_ & _ & _ & _ & [Fresh|(b & n & Prev & Start & Stop)]).
* left;lia.
* pose proof(Prev c k(or_intror Piece))as Apart.
unfold segment_apart in *;lia.
+ exact(account_table_piece_apart _ _ _ _ _ _ _ _ _ _ A Piece (or_intror(or_intror Member))).
Qed.
End Qz35d0.

Module Qz35d1.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35ce Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

(* Only the original directory, list headers and table words must be
   carried across the prior merge and the subsequent driver. *)
End Qz35d1.

Module Qz35d2.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Local Example history_keeps_directory:
keeps_key(strlit "bal_accounts")after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz35d2.

Module Qz35d3.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz7e.
Import Qz39b Qz67b Qz67d Qz6af Qz681 Qz186 Qz141d Qz141b.
Import Qz15e7 Qz15ea Qz15eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz15ec Qz10a8 Qz10a9 Qz15f7 Qz164a.


Import Qz35cc Qz15f0 Qze55 Qz9fd.


Import Qz35cd Qz1967 Qzf0b Qz211a Qz11fa Qzd6c Qzc30 Qz9f7.
Import ListNotations.

Import Qz2b89 Qz35ce Qz164e.
Import Qz2b68 Qz2b69.
Import Qz1437.
Import SourceSemantics.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz19d Qz1d Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz50 Qz173d Qz173e Qz1740.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz17e3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz511 Qz4be Qz112e Qz9b4 Qz248 Qz31c Qz8c Qz684 Qza01.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz19a9 Qz680.
Import Qz14fd Qz5f5 Qz5f6.
Import Qz65a Qz51 Qz52 Qz19ad Qz659 Qz5f7.
Import Qz19ae Qz1444 Qzefa Qz66d Qz6b5 Qz183 Qz6b0.
Import Qz19af Qz15c1 Qz15c3.
Import Qz464.
Import extra.
Import Qz3c Qz63 Qz3e Qz2f9 Qz4c Qz15d Qz3a7 Qz70 Qz159 Qz4d.
Import Qz1c8 Qz634 Qz63a Qz638 Qz5f2.
Import Qz63c Qz63b.
Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz5c4 Qz161 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz562.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.

Import Qz1b.
Import Qz69c Qz68d Qz69b.
Import Qz685.
Import Qz98f Qz991 Qz6ae Qz54c Qz7f Qz1c1.
Import Qz18c.
Import Qz19b0 Qz992 Qzd66 Qz15b9 Qz1716 Qz889 Qz2f5 Qz99a Qz9e5 Qzc2d.
Import Qz19b1 Qz1175 Qz1edc Qz2a19.
Import Qz2a9b Qz1a8d Qz15e6 Qz2a9c.
Import Qz2a9d Qz1a91 Qz2a9e Qz26ba Qz1a52.
Import Qz2a9f Qz2aa0 Qz171d Qz1a40 Qz19b6 Qzd78.
Import Qz2a8d Qz266e Qz1a11 Qz1a27 Qz2671.
Import Qz2aa1 Qz2aa3 Qz1654.
Import Qz175c Qz2b88 Qz15bd Qzd6b Qzd68 Qzd62 Qz1599.
Import Qz1158.
Import Qz2640.
Import Qz1554.
End Qz35d3.

Module Qz35d4.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qzdb Qz46 Qz4b Qz17 Qz162 Qz7e.
Import Qz39b Qz67b Qz67d Qz6af Qz681 Qz186 Qz141d Qz141b.
Import Qz15e7 Qz15ea Qz15eb.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz15ec Qz10a8 Qz10a9 Qz15f7 Qz164a.


Import Qz35cc Qz15f0 Qze55 Qz9fd.


Import Qz35cd Qz1967 Qzf0b Qz211a Qz11fa Qzd6c Qzc30 Qz9f7 Qz67b Qz15e7.
Import lemmas.
Import ListNotations.

Import Qz35ce Qz13de Qz50 Qz1654 Qz19d0 Qz164e Qz14e6.


Lemma registry_through_mark {F} X (origin last en z finish sys:state 64 F) hp rows R packet tab (h:word 64):
xgroup_inv X origin last hp rows R packet ->
accounts_inv last hp tab rows R X ->
state_frame en=state_frame last ->
owns_kept (scan_private last hp tab rows R X) en z ->
state_frame sys=state_frame finish ->w2n hp<=w2n h ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a) ->
owns_kept (scan_private last hp tab rows R X) last sys.
Proof.
intros Group Accounts E Keep S Le Mark p len a Part W.
destruct(scan_private_span X origin last hp rows R packet tab Group Accounts p len Part)as(_ & _ & End & _).
transitivity(memory finish a);[exact(f_equal(fun x=>memory x a)S)|].
rewrite Mark;[|unfold contained_word in W;lia|].
2: { intros Eq;subst a.
destruct Group as(((Rows & _) & _) & Below & _ & Sep & _ & Out & _).
destruct(Below packet 96 Out)as(_ & _ & Bound).
pose proof(frame_slot_offset packet 40 ltac:(pose proof(w2n_lt hp);lia))as Off.
unfold contained_word in W.
destruct Part as[[(L & Ne)|(ad & r & H & Case)]|Table].
- destruct(Sep packet 96 p len Out L)as[(_ & Eq)|Apart];[congruence|unfold segment_apart in Apart;lia].
- destruct(Rows ad r H)as(_ & _ & (_ & _ & Clear & _) & Free & _).
destruct Case as[(-> & ->)|Part].
+ specialize(Free packet 96 Out);unfold outside_bytes in Free;lia.
+ specialize(Clear packet 96 p len Out Part);unfold segment_apart in Clear;lia.
- pose proof(account_table_piece_apart last hp tab (prot_regions rows R X) (acc_vals rows)
(prot_regions rows R X) p len packet 96 (proj2(proj2 Accounts)) Table (or_introl Out))as Apart.
unfold segment_apart in Apart;lia. }
rewrite(Keep p len a Part W);exact(f_equal(fun x=>memory x a)E).
Qed.
End Qz35d4.

Module Qz35d5.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qz1cba Qz6b5 Qz19b1 Qzc30 Qz3496 Qz2b93 Qz3497 Qz314f Qz5 Qz9fd Qz9f7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A prior inner is separate from the block rows even after read-mark
   relocation. A writer may use the snapshot at its own entry. *)
Import Qz3498 Qz1822 Qz67b Qz1654 Qz9ec.

(* A target is used only for its footprint. Place the 24-byte order
   segment over a requested word and fit the other three segments
   inside one reserved 96-byte buffer. *)
Definition scan_window (base pos:word 64):table_instance:=
{|table_address:=base;table_bytes:=8;table_lanes:=1;
table_arrays_at:={|array_keys:=base;array_nodes:=base;array_order:=pos;array_half:=1|}|}.

Lemma scan_window_cover (P:word 64->N->Prop) (tx:word 64):
(forall p n,P p n ->24<=n /\w2n p+n<=w2n tx) ->
(exists base n,P base n /\96<=n) ->
forall p n a,P p n ->contained_word p n a ->
exists q, (forall c k,instance_segments q c k ->24<=k /\
exists b len,P b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len) /\
exists c k,instance_segments q c k /\contained_word c k a.
Proof.
intros Bounds (base & size & Buf & Big) p n a Piece W.
destruct(Bounds p n Piece)as(Min & Upper).
set(i:=N.min (w2n a)(w2n p+n-24)).
set(pos:=n2w i:word 64).
assert(H:w2n pos=i).
{ unfold pos;rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt a);lia]. }
unfold contained_word in W.
exists(scan_window base pos);split.
- intros c k Case.
change((c=base /\k=88) \/ (c=base /\k=24) \/ (c=base /\k=96) \/ (c=pos /\k=24))in Case.
destruct Case as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];split;try lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists p,n;unfold i in *;repeat split;try assumption;lia.
- exists pos,24;split;[right;right;right;split;reflexivity|].
unfold contained_word;unfold i in *;lia.
Qed.
Definition clear_scan (sys:S) bs (tx arr:word 64) (P:word 64->N->Prop) :=
(forall c len,P c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx) /\
(exists base n,P base n /\96<=n) /\
(exists w prev,live_cache sys w prev /\forall b k c len,instance_segments prev b k ->P c len ->segment_apart b k c len) /\
(forall u,account_snapshot sys u bs tx ->
forall hp old,List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready u hp r) ->
forall r,List.In r old ->forall b k c len,instance_segments r b k ->P c len ->segment_apart b k c len).

Theorem clear_scan_kept (sys s t:S) bs tx arr P:
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
clear_scan sys bs tx arr P ->
(forall q,target_clear sys bs tx arr q ->
forall c k,instance_segments q c k ->w2n arr+128<=w2n c ->
forall a,contained_word c k a ->memory t a=memory s a) ->
owns_kept P s t.
Proof.
intros Floor Key (Bounds & Buffer & (w & prev & Cache & Gap) & Rows) Keep p n a Piece W.
destruct(scan_window_cover P tx (fun b len J=>proj2(Bounds b len J)) Buffer p n a Piece W)
as(q & Cover & c & k & Seg & Cell).
assert(Limits:forall b len,instance_segments q b len ->
w2n arr+128<=w2n b /\24<=len /\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size & d & m & D & L & R).
specialize(Bounds d m D);lia. }
refine(Keep q _ c k Seg (proj1(Limits c k Seg)) a Cell).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m (-> & ->) Part;left;unfold receipt_region_size;specialize(Limits d m Part);lia.
- split.
+ exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Gap b len e l B E);unfold segment_apart in *;lia.
+ intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold segment_apart in *;lia.
Qed.
End Qz35d5.

Module Qz35d6.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz34ab Qz3497 Qz314f Qz19b1 Qz19ae Qz9ec Qz1822 Qzc2d Qz67b Qz9fd Qzdb Qz46 Qz1654.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35d5 Qz35ce Qz164a Qz164e Qz19d5 Qz164f Qz2692 Qz2b93 Qz1cba Qz9f7 Qz39b Qz4b Qz6b5.
End Qz35d6.

Module Qz35d7.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz34ab Qz3497 Qz314f Qz19b1 Qz19ae Qz9ec Qz1822 Qzc2d Qz67b Qz9fd Qzdb Qz46 Qz1654.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35d5 Qz35ce Qz164a Qz164e Qz19d5 Qz164f Qz2692 Qz2b93 Qz1cba Qz9f7 Qz39b Qz4b Qz6b5.

Import Qz3498 Qz2b8b.
Import finite_map.

(* The index arrays may have moved after the packet was allocated.
   Use their actual segment bounds, including at the later snapshot. *)
Theorem saved_index_clear (last z sys:S) bs arr tx packet hp h0 previous prior oldOwn oldTx world item ws ix:
instance_ready last hp ix ->
w2n arr+128<=w2n(table_address ix) ->
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
top_state z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,instance_segments ix b k ->oldOwn b k) ->
live_cache last ws item ->live_cache sys world item ->
(forall v q,live_cache last v q ->forall b len c k,
instance_segments ix b len ->instance_segments q c k ->w2n bs<w2n c+k ->
segment_apart b len c k) ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
target_clear sys bs tx arr ix.
Proof.
intros R Floor Order KeyBound Before Age Upper Top Packet Inc Start Live Cache Write.
assert(Span:forall c len,instance_segments ix c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(instance_span last hp ix c len R Part)as(A & C).
destruct R as(Base & _ & Stride & Contents).
pose proof(table_contents_segments last hp _ _ _ _ Contents Base Stride c len Part)as(_ & B & _);lia. }
split;[intros c len Part;specialize(Span c len Part);lia|].
split.
- intros b len d m (-> & ->) Part;left;unfold receipt_region_size;specialize(Span d m Part);lia.
- split.
+ exists world,item;split;[exact Live|].
intros b k c len Seg Part.
destruct(N.lt_ge_cases (w2n bs)(w2n b+k))as[High|Low].
* specialize(Cache ws item Start c len b k Part Seg High);unfold segment_apart in *;lia.
* left;specialize(Span c len Part);lia.
+ intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & (Group & _) & _ & Gap & Bounds & _ & Key & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->gas_cell sys bs i=gas_cell z bs i).
{ intros i Bound;unfold gas_cell;apply Write.
- rewrite frame_slot_offset by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->instance_ready z h0 q ->owns_kept(instance_segments q)z sys).
{ intros q In ReadyQ p width a Piece0 Cell.
pose proof(proj2(instance_span z h0 q p width ReadyQ Piece0))as Fit.
pose proof(proj2(Group q In) packet 96 p width Packet Piece0)as Away.
unfold contained_word in Cell;unfold segment_apart in Away.
apply Write;[lia|]. intros ->;rewrite frame_slot_offset in Cell by lia;lia. }
pose proof(saved_account_snapshot z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases (w2n b) (w2n tx))as[Early|Late].
* destruct(account_snapshot_segments z build bs tx h0 previous Rows Ready
(account_snapshot_trans z sys build bs tx Seed FromSys) ht old Table Fresh r I b k Seg Early)
as(q & Q & Piece).
destruct(proj2(Group q (in_or_app _ _ _(or_introl Q))) c len b k (Inc c len Part) Piece);[now right|now left].
* right;specialize(Span c len Part);lia.
Qed.
End Qz35d7.

Module Qz35d8.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz34ab Qz3497 Qz314f Qz19b1 Qz19ae Qz9ec Qz1822 Qzc2d Qz67b Qz9fd Qzdb Qz46 Qz1654.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35d5 Qz35ce Qz164a Qz164e Qz19d5 Qz164f Qz2692 Qz2b93 Qz1cba Qz9f7 Qz39b Qz4b Qz6b5.

Import Qz3498 Qz2b8b.
Import finite_map.

Import Qz35d7 Qz2b8c Qzefa Qz1444 Qz15ec Qz13e7 Qz1a29.
Import panProps.

(* The merge keeps index segments. The mark only writes to the
   packet, which is disjoint from each segment even after growth. *)
Theorem marked_storage_clear (last origin z sys:S) bs arr tx packet hp h0 previous prior oldOwn oldTx world item ix registry regions X:
xgroup_inv X origin last hp registry regions packet ->
instance_ready last hp ix ->
(forall b k,instance_segments ix b k ->X b k) ->
w2n arr+128<=w2n(table_address ix) ->
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
top_state z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,instance_segments ix b k ->oldOwn b k) ->
owns_kept (instance_segments ix) last z ->
memaddrs sys=memaddrs last ->be sys=be last ->
FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
storage_cache_header sys bs ->live_cache sys world item ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
instance_ready sys tx ix /\ target_clear sys bs tx arr ix.
Proof.
intros ((_ & Sep & _) & _ & _ & _ & _ & Region & _) Ready Covered Floor Order Key Before Age Upper
Top Packet Inc Kept Dom Byte Name (q & Named & Read & Cache) Live Write.
assert(At:forall bound:word 64,w2n hp<=w2n bound ->instance_ready sys bound ix).
{ intros bound Grow;destruct Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(table_contents_frame last sys hp bound _ _ _ (table_lanes ix) _
Contents Grow Width eq_refl Dom Byte _)))).
intros b len a Part Cell.
destruct(Sep b len (Covered b len Part))as(_ & _ & End & Apart & _).
specialize(Apart packet 96 Region).
refine(eq_trans (Write a _ _) (Kept b len a Part Cell));unfold contained_word in Cell;[lia|].
intros ->;unfold segment_apart in Apart.
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
rewrite frame_slot_offset in Cell by(pose proof(w2n_lt h0);lia);lia. }
rewrite Named in Name;injection Name as Same.
rewrite Same,(read_reusable_instance sys h0 ix (fresh_instance_is_reusable sys h0 ix (At h0 Age)))in Read.
subst q;split;[apply At;lia|].
exact(saved_index_clear sys z sys bs arr tx packet h0 h0 previous prior oldOwn oldTx world item world ix
(At h0 Age) Floor Order Key Before (N.le_refl _) Upper Top Packet Inc Live Live Cache Write).
Qed.
End Qz35d8.

Module Qz35d9.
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
Import Qzd6b Qzc2d Qz1cba Qz268e Qz13e7 Qz13e5 Qzd62 Qz266e Qzdb Qz3 Qz2f5 Qz161 Qzd68 Qz46 Qz2671 Qz17 Qz2b89 Qz19d Qz7e Qz2b8c Qz2b8b Qz1a27 Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz2a8d Qz9ec Qz1a11 Qz1a40 Qz26ba Qz211a Qz19ae Qz5f4 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35d8 Qz3498 Qz2ba6 Qz19b1 Qz1654 Qz164a Qz1cba Qz1a3f Qz1a38 Qz15ec Qz162.

Theorem merge_storage_reentry (initial s z sys:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached Qz1d.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
stable_source_rows s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_directory s tx hp0 outer sources ->storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
storage_index_protected s bs tx buf arr ->scan_headers s msg ->named_storage_index_covered s X ->
96<=bytes ->(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
w2n bs+80<=w2n arr+128 ->w2n bs+80<=w2n packet ->
heap_ptr_at z h ->w2n h<=w2n bound ->
memaddrs sys=memaddrs s ->be sys=be s ->
FLOOKUP(globals sys)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
storage_cache_header sys bs ->live_cache sys world item ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
exists ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\instance_ready sys bound ix /\target_clear sys bs bound arr ix /\
w2n arr+128<=w2n(table_address ix) /\(forall b k,instance_segments ix b k ->X b k).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Cover Big Late OrderB RoomB Hp Bound Dom Byte Key Cache LiveSys Write.
destruct(indexed_storage_workspace_layout s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & Apart).
pose proof(storage_index_reservation s bs tx msg fence first owns buf arr hpt st (proj1 Reg)
Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->table_bytes r=32 ->apart_from(instance_segments st)r).
{ intros r I Width;apply apart_instances;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(merge_registered_catalog initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(instance_segments st) Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)
as(_ & (region & Inc & Keep & _) & _).
destruct(beacon_packet_registry initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(instance_segments st) Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep Big Late)
as(top & previous & prior & oldOwn & Top & _ & Packet & More & (limit & _ & Limit & Grow) & _).
assert(top=h)by(pose proof(proj1 Top)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst top.
specialize(Grow hpt Ht).
assert(Low:w2n arr+128<=w2n(table_address st)).
{ destruct(proj1 Reg)as(hp & old & fresh & warm & H & Al & Cap & B & Gl & F & Msg & End0 & Bs & Ts & Bl & Tr & W & Group & _).
unfold heap_ptr_at in Ht,H;rewrite Ht in H;injection H as <-.
exact(proj1(Protected hpt old fresh st Ht Bl Tr
(fun r I=>proj1(proj1 Group r (in_or_app _ _ _ (or_introl I)))) Name Live)). }
pose proof(Cover hpt st Ht Name Live)as Covered.
pose proof Reg as(_ & hp & parts & records & zones & old & fresh & index & A & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (start & registry' & regions & Group0 & _) & _) & _).
unfold heap_ptr_at in Ht,A;rewrite Ht in A;injection A as <-.
assert(Kept:owns_kept(instance_segments st)s z).
{ intros b k a Part Word;exact(Keep b k a (Inc b k(or_intror(or_intror Part))) Word). }
pose proof(marked_storage_clear s start z sys bs arr bound packet hpt h previous prior oldOwn tx world item st registry' regions X
Group0 Live Covered Low OrderB ltac:(lia) RoomB ltac:(lia) Bound Top Packet More Kept Dom Byte (eq_trans Key Name)
Cache LiveSys Write)as(Ready & Clear).
exists st;exact(conj(eq_trans Key Name)(conj Size(conj Ready(conj Clear(conj Low Covered))))).
Qed.
End Qz35d9.

Module Qz35da.
Import Qz2b8b Qz268e.
Import Qz1a20.
Import Qz50.
Import Qz1a38.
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
Import Qzd6b Qzc2d Qz1cba Qz268e Qz13e7 Qz13e5 Qzd62 Qz266e Qzdb Qz3 Qz2f5 Qz161 Qzd68 Qz46 Qz2671 Qz17 Qz2b89 Qz19d Qz7e Qz2b8c Qz2b8b Qz1a27 Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz2a8d Qz9ec Qz1a11 Qz1a40 Qz26ba Qz211a Qz19ae Qz5f4 Qz1175.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2b8e Qz2b77 Qz2692 Qz164a Qz164e Qz1a29 Qz1a3f Qz162.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2b8f Qz2b90 Qz19b1 Qz9f7 Qz2b8b.

Import Qz2b91 Qz35ce Qz35d3 Qz35d4 Qzd6b Qz4b Qz19d1 Qz2a54 Qz26b7 Qz1654.

(* A single scan supplies all the witnesses. The memory equalities here
   reach the history entry, before the next packet is allocated. *)
Definition saved_scan (sys:S) bs (arr:word 64) item (last:S) hp dir origin packet registry regions records zones X :=
exists ws pl msg,
xgroup_inv X origin last hp registry regions packet /\
accounts_inv last hp dir registry regions X /\
private_storage_apart registry regions records zones /\
scan_cache_data last ws bs pl msg X item /\
X (n2w 88)(w2n arr+128-88) /\
FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\
directory_floor sys bs hp /\
(forall top,heap_ptr_at sys top ->w2n hp<=w2n top) /\
memaddrs sys=memaddrs last /\be sys=be last /\
owns_kept (scan_private last hp dir registry regions X) last sys.

Import Qz35d5 Qz35d6 Qz2ba6 Qzd6c.
Import Qz14be Qz1967.
Import Qz2b89 Qz2b68 Qz15bd Qz14e7 Qz2ff Qz17 Qz46 Qz1a3 Qzdb.

Import Qz35d9 Qz1a25 Qz26f8 Qz3498.

Definition saved_storage (sys:S) bs tx arr (oldX:word 64->N->Prop) :=
exists ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\instance_ready sys tx ix /\target_clear sys bs tx arr ix /\
w2n arr+128<=w2n(table_address ix) /\(forall b k,instance_segments ix b k ->oldX b k).

Definition saved_scan_sources (last sys:S) hp dir packet bs arr buf records zones X :=
exists pl rows n bo tx log cell floor stop msg fence first parts,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
indexed_storage_loop_state last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
account_scan_workspace last bs tx buf arr msg owns X /\
catalog_directory last hp dir parts records zones /\
storage_index_protected last bs tx buf arr /\carries_residents last sys dir /\builder_index_origin last sys /\
storage_cache_layout last bs /\scan_headers last msg /\same_storage_index last sys /\
(exists st,FLOOKUP(globals last)(builder_index_name true)=Some(ValWord(table_address st)) /\
table_bytes st=60 /\catalog_instance last hp parts records zones st) /\

(forall bound,heap_ptr_at sys bound ->storage_cache_header sys bs ->saved_storage sys bs bound arr X).
End Qz35da.

Module Qz35db.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz35d5 Qz2b91 Qz3498 Qz9ec.

(* The saved scan needs only separation from the old registry. Its
   original directory may have used larger zones than the current one. *)
Definition registry_clear_area (registry:word 64->table_instance->Prop)
(regions:word 64->N->Prop) (b:word 64) n:=
forall c k,regions c k \/ (exists ad r,registry ad r /\instance_segments r c k) ->
segment_apart b n c k.
Definition clear_records registry regions:=fun ad=>registry_clear_area registry regions ad 40.
Definition clear_zones registry regions:list_zones:=fun _ _=>registry_clear_area registry regions.




(* The earlier scan gives the backing memory. Only the reservation and
   catalog obligations for the current builder need its new layout. *)
Definition current_scan_inputs (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX records0 zones0 :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
storage_index_protected b bs tx buf arr /\message_warm_order b msg /\named_builder_indices_apart b /\
storage_index_origin sys b /\named_storage_index_covered b X /\
account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
(forall ad,records ad ->records0 ad \/w2n hp0<=w2n ad) /\
(forall c k,catalog_regions records zones c k ->catalog_regions records0 zones0 c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .
End Qz35db.

Module Qz35dc.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz154f Qz14e7 Qz14be Qz9fd Qz67b Qz9f7 Qz13e7 Qzefa Qz1444.

Import Qz1430 Qz1431 Qz10a8 Qzdb Qz46 Qz4b.
Import Qz2b67.
Open Scope N_scope.


(* Retain just the portions of a catalog zone also covered by the
   history driver's read invariant. Both descriptions read the same
   vector header, including the capacity word. *)
Definition shared_zones (zs:list_zones)(area:word 64->N->Prop):list_zones:=
fun ad k b len=>covers_list_region (zs ad k) b len /\ covers_list_region area b len.

Lemma shared_catalog {F}(s:state 64 F) hp dir ps rs zs area:
catalog_directory s hp dir ps rs zs ->resident_reads s rs area ->
catalog_directory s hp dir ps rs (shared_zones zs area).
Proof.
intros(H & Name & Low & Bounds & Index & [At Rc Cov Sep Pair Fit]) Reads.
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l & d & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Head & Buf).
destruct(Reads ad A k)as(r & q & m & c & S & (D & _ & C) & _ & _ & _ & _ & _ & Room & Hd & Data).
rewrite Slot in S;injection S as <-.
destruct W as(D0 & Count & C0);rewrite D0 in D;injection D as <-.
rewrite C0 in C;injection C as Eq.
pose proof(w2n_lt heap_limit)as Limit.
rewrite !N.mod_small in Eq by nia;subst c.
exists l,d,n,cap;split;[exact Slot|split;[unfold vector_words;auto|]].
do 6(split;[assumption|]);split.
+ exists l,24;split;[split;assumption|lia].
+ exists d,(cap*account_list_width k);split;[split;assumption|lia].
- exact Rc.
- intros ad k b n A [(p & m & Z & L & U) _].
destruct(Cov ad k p m A Z)as(q & r & Q & B & E);exists q,r;split;[exact Q|lia].
- intros ad peer k b n A B [(p & m & Z & L & U) _].
specialize(Sep ad peer k p m A B Z);unfold segment_apart in *;lia.
- intros ad peer i j A B Diff b n p k [(q & m & Z & L & U) _] [(r & t & T & E & G) _].
specialize(Pair ad peer i j A B Diff q m r t Z T);unfold segment_apart in *;lia.
- intros ad k b n A [(p & m & Z & L & U) _];specialize(Fit ad k p m A Z);lia.
Qed.
End Qz35dc.

Module Qz35dd.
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
Import Qz14be Qz13e7 Qz1428 Qz14e8 Qz14f3 Qz1550 Qz14e7 Qz154f Qz1757 Qz17 Qz67b Qz9fd Qz162 Qz9f7.
Open Scope N_scope.

Import Qz164f Qz14e6 Qz19d0 Qz164e Qz35ce Qz2b72 Qz1654.

(* A directory segment is determined by the header, independently of
   which account reservations were used to certify its separation. *)
Lemma scan_directory_piece {F}(s:state 64 F) hp dir registry R X parts b n:
accounts_inv s hp dir registry R X ->
directory_table_piece s hp dir 20 24 parts b n ->
scan_private s hp dir registry R X b n.
Proof.
intros(_ & _ & Accounts)(ks & ns & ord & pos & cap & Layout & Limit & Min & Count & Sep & Piece).
right;exists ks,ns,ord,pos,cap;do 4(split;[assumption|]);split;[|exact Piece].
apply separated_from_parts;intros p len Own c k Seg.
refine(account_table_piece_apart s hp dir _ _ parts c k p len Accounts _ Own).
exists ks,ns,ord,pos,cap;repeat first[assumption|split].
Qed.

Theorem scan_record_index {F}(s t:state 64 F) hp top dir registry R X parts records zones:
accounts_inv s hp dir registry R X ->
catalog_directory s hp dir parts records zones ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept (scan_private s hp dir registry R X) s t ->
builder_index t top dir 20 24 parts (fun _ ad=>records ad).
Proof.
intros Accounts (_ & _ & _ & _ & Index & _) Grow D B Keep.
refine(directory_table_piece_frame s t hp top dir 20 24 3 parts parts records Index Grow D B eq_refl
(or_introl(or_introl eq_refl)) (or_introl eq_refl) _).
intros b n P a W;exact(Keep b n a(scan_directory_piece s hp dir registry R X parts b n Accounts P) W).
Qed.

Lemma scan_records_meet {F}(s:state 64 F) hp tab parts records zones more others:
catalog_directory s hp tab parts records zones ->
builder_index s hp tab 20 24 more (fun _ ad=>others ad) ->
catalog_directory s hp tab parts (fun v=>records v /\others v) zones.
Proof.
intros(H & N & L & B & Index & Lists)Alt.
refine(conj H(conj N(conj L(conj B(conj (history_builder_meet s hp tab parts records more others Index Alt) _))))).
destruct Lists as[A C D E G I];constructor.
- intros v [R _];exact(A v R).
- intros v [R _];exact(C v R).
- intros v k b len [R _];exact(D v k b len R).
- intros v q k b len [R _][Q _];exact(E v q k b len R Q).
- intros v q k j [R _][Q _];exact(G v q k j R Q).
- intros v k b len [R _];exact(I v k b len R).
Qed.
End Qz35dd.

Module Qz35de.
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
Import Qz14be Qz13e7 Qz1428 Qz14e8 Qz14f3 Qz1550 Qz14e7 Qz154f Qz1757 Qz17 Qz67b Qz9fd Qz162 Qz9f7.
Open Scope N_scope.

(* Only values actually stored at allocated terminals must be in both sets. *)
Lemma memory_builder_meet {F}(s x:state 64 F) top hp tab parts records more others:
builder_index s hp tab 20 24 parts(fun _ v=>records v) ->
builder_index (set_memory (memory s) x) top tab 20 24 more(fun _ v=>others v) ->
builder_index s hp tab 20 24 parts(fun _ v=>records v /\ others v).
Proof.
intros [E|(Live & ns & nx & Nodes & Next & Values)] Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks & ms & ord & half & _ & Header & _)|(_ & ms & mx & M & X & Entries)].
- pose proof(proj2(Header 64 (n2w 1) (or_intror(or_introl eq_refl))))as One.
change(Qzdb.gas_cell s tab 64=Word(n2w 1))in One;rewrite (proj2 Next) in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;change(Qzdb.gas_cell s tab 40=Word ms)in N;rewrite(proj2 Nodes)in N;injection N as <-.
pose proof(proj2 X)as P;change(Qzdb.gas_cell s tab 64=Word mx)in P;rewrite(proj2 Next)in P;injection P as <-.
exact(Entries i v Range Tag Val s (fun _ _ _ _ _=>eq_refl)).
Qed.


Import Qz2b73 Qz2ba7 Qz2b67 Qz327d Qz32ac Qz14e6 Qz46 Qz50.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The two indices need not have the same allocator frontier. Transport
   the first on its own domain, then compare terminal words in memory. *)
Theorem published_resident_index (x tailfin before b:S) dir area tx packet stop bs pl rows count bo arr log buf msg fence first hp parts records:
history_reads_within x dir (bounded_reads area tx) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows count bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
builder_index b hp dir 20 24 parts (fun _ ad=>records ad) ->
exists others,builder_index b hp dir 20 24 parts (fun _ ad=>records ad /\others ad) /\
(forall ad,records ad /\others ad ->area ad 40) /\
resident_reads b (fun ad=>records ad /\others ad) area.
Proof.
intros(top & ps & rs & zs & D & Read & _ & Lists) Past (_ & _ & _ & Write & _) Frame Low Fit Index.
assert(Keep:forall p n,directory_read_piece x top dir ps rs zs p n ->
forall a,contained_word p n a ->memory b a=memory x a).
{ intros p n P a W;destruct(directory_piece_bounds x top dir ps rs zs D p n P)as(L & N & _).
pose proof(proj1(Read p n P))as U.
rewrite(f_equal(fun z=>memory z a)Frame : memory b a=memory before a).
rewrite Write;[exact(Past p n a L N U W)|].
intros i I ->;unfold contained_word in W;rewrite frame_slot_offset in W by(pose proof(w2n_lt stop);lia);lia. }
exists rs;split.
- refine(memory_builder_meet b x top hp dir parts records ps rs Index _).
destruct D as(_ & _ & _ & _ & Alt & _).
refine(directory_table_piece_frame x (set_memory (memory b) x) top top dir 20 24 3 ps ps rs Alt
(N.le_refl _) eq_refl eq_refl eq_refl (or_introl(or_introl eq_refl)) (or_introl eq_refl) _).
intros p n P;exact(Keep p n (or_introl P)).
- split;[intros ad [_ A];exact(proj2(Read ad 40 (or_intror(or_introl(conj A eq_refl)))))|].
pose proof(resident_reads_frame x b top dir ps rs zs _ Lists Keep)as After.
intros ad [_ A] k;refine(resident_list_enlarge b (bounded_reads area tx) area _ _ _ _ (After ad A k)).
intros p n P;exact(proj2 P).
Qed.
End Qz35de.

Module Qz35df.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz1757.


Import Qz19b6 Qz35dc Qz2b67 Qz1428 Qz35dd Qz14ef Qz14e9 Qz154e Qz14f3 Qz1a25 Qz1430 Qz14be Qz13e7.

(* An independent directory index can restrict the records. The read
   invariant can restrict the storage assigned to each account list. *)
Lemma refine_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra next:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> list_zones ->Prop)
more (others:word 64->Prop) area top:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
heap_ptr_at s top ->builder_index s top dir 20 24 more (fun _ ad=>others ad) ->
resident_reads s others area ->
(forall ps rs zs, catalog_directory s top dir ps rs zs ->extra top ps rs zs ->
next top ps (fun ad=>rs ad /\others ad) (shared_zones zs area)) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns next.
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & H & Dir & Rows & Tx & Group & Ready & Sep & Name & Bytes & Low & Live & Apart & Away & Safe & Floor & Bound & Scan & ((Prot & Warm) & E) & IX) Hp Alt Reads Step.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
set(rs:=fun ad=>records ad /\others ad);set(zs:=shared_zones zones area).
assert(P:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region parts rs zs b k).
{ intros b k (Cov & Rec & Z);split;[exact Cov|split].
- intros ad [A _];exact(Rec ad A).
- intros ad j p len [A _] [(q & m & Q & L & U) _].
specialize(Z ad j q m A Q);unfold segment_apart in *;lia. }
assert(Table:forall r,catalog_separates_table parts records zones r ->catalog_separates_table parts rs zs r).
{ intros r R b k K;exact(P b k (R b k K)). }
split;[exact T|exists top,parts,rs,zs,old,fresh,index].
split;[exact Hp|split].
- apply shared_catalog.
+ exact(scan_records_meet s top dir parts records zones more others Dir Alt).
+ intros ad [_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r (Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+ destruct Floor as(L & A & Z);split;[exact L|split].
* intros ad [R _];exact(A ad R).
* intros ad j b k [R _] [(q & m & Q & B & U) _];specialize(Z ad j q m R Q);lia.
+ split;[exact Bound|split].
* destruct Scan as(B & X & C & Y & K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
* split;[|exact IX];split;[|exact(Step parts records zones Dir E)].
split;[exact(P _ _ Prot)|].
destruct Warm as(W & warm & Rep & All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A & B);exact(conj A(Table r B)).
Qed.
End Qz35df.

Module Qz35e0.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz1757.


Import Qz19b6 Qz35dc Qz2b67 Qz1428 Qz35dd Qz14ef Qz14e9 Qz154e Qz14f3 Qz1a25 Qz1430 Qz14be Qz13e7.


Import Qz35de Qz35df Qz2b73 Qz2ba7 Qz327d Qz32ac Qz35cf Qz151e.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem published_scan_clear (x tailfin before b:S) dir area tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor owns oldX X hp0:
history_reads_within x dir (bounded_reads area tx) ->
(forall p len,covers_list_region area p len ->area p len) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
let bytes:=w2n stop-w2n packet in
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
(forall ad,records ad ->area ad 40 \/w2n hp0<=w2n ad) /\
(forall c k,catalog_regions records zones c k ->
catalog_regions (fun ad=>area ad 40) (fun _ _=>area) c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix).
Proof.
intros Read Down Past Pub Frame Low Fit bytes Scan.
pose proof Scan as(_ & hp & parts & records & zones & old & fresh & index & H & (_ & _ & _ & _ & I & _) & _).
destruct(published_resident_index x tailfin before b dir area tx packet stop bs pl rows n bo arr log buf msg fence first
hp parts records Read Past Pub Frame Low Fit I)as(others & Alt & Ad & Lists).
refine(refine_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ _
parts _ area hp Scan H Alt Lists _).
intros ps rs zs D (Res & ix & Name & Width & Ready & Protected).
split;[exact Res|split;[intros ad [_ A];left;exact(Ad ad A)|split]].
- intros c k (ad & i & [_ A] & _ & Cover);left;exists ad,i;split;[exact(Ad ad A)|exact(Down c k Cover)].
- exists ix;split;[exact Name|split;[exact Width|split;[exact Ready|]]].
intros p len P;destruct(Protected p len P)as(Cov & Rec & Z);split;[exact Cov|split].
+ intros ad [A _];exact(Rec ad A).
+ intros ad j q m [A _] [(r & t & R & L & U) _].
specialize(Z ad j r t A R);unfold segment_apart in *;lia.
Qed.
End Qz35e0.

Module Qz35e1.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz35d5 Qz2b91 Qz3498 Qz9ec.

Import Qz35db Qz35e0 Qz2b73 Qz2ba7 Qz327d Qz32ac Qz1430.

Definition current_reservations (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
storage_index_protected b bs tx buf arr /\message_warm_order b msg /\named_builder_indices_apart b /\
storage_index_origin sys b /\named_storage_index_covered b X /\
account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .

Theorem current_from_publication (sys x tailfin before b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp oldX registry regions:
history_read_seed sys (bounded_reads (bounded_reads (registry_clear_area registry regions) tx)) ->
(forall area,history_read_seed sys (bounded_reads area) ->history_reads_within x dir area) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
current_reservations sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX ->
current_scan_inputs sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX
(clear_records registry regions) (clear_zones registry regions).
Proof.
intros Seed At Past Pub Frame Low Size (X & P & W & A & O & C & Work & Scan).
exists X;do 6(split;[assumption|]).
refine(published_scan_clear x tailfin before b dir (registry_clear_area registry regions) tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor _ oldX X hp (At _ Seed) _ Past Pub Frame Low Size Scan).
intros p len (q & m & Q & L & U) c k K;specialize(Q c k K);unfold segment_apart in *;lia.
Qed.
End Qz35e1.

Module Qz35e2.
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
Import Qz14be Qz13e7 Qz1428 Qz14e8 Qz14f3 Qz1550 Qz14e7 Qz154f Qz1757 Qz17 Qz67b Qz9fd Qz162 Qz9f7.
Open Scope N_scope.

Import Qz164f Qz14e6 Qz19d0 Qz164e Qz35ce Qz2b72 Qz1654.


Import Qz2b67 Qz2ba7 Qz164a Qz1a0b Qz19d1 Qz1430 Qz1431.

(* The directory, account index and resident vectors all avoid the
   saved storage registry. The protected region can be larger than
   the live words that need to survive the merge. *)
Lemma private_scan_reads {F}(origin s:state 64 F) hp tab parts records zones bs X registry R packet
(area:word 64->N->Prop):
xgroup_inv X origin s hp registry R packet ->
accounts_inv s hp tab registry R X ->
catalog_directory s hp tab parts records zones ->
private_storage_apart registry R records zones ->
account_index_tables_covered s bs X ->
(forall b len,(forall c k,R c k \/ (exists ad r,registry ad r /\instance_segments r c k) ->
segment_apart b len c k) ->area b len) ->
catalog_reads_within s hp tab parts records zones (bounded_reads area hp).
Proof.
intros((_ & Sep & _) & _) (_ & _ & Accounts) Dir Private Ind Clear.
pose proof Dir as(H & _ & _ & _ & _ & Lists).
pose proof Lists as[At _ _ _ _ Limit].
assert(Zone:forall b len,catalog_regions records zones b len ->bounded_reads area hp b len).
{ intros b len Z;split.
- destruct Z as(ad & j & A & J);exact(Limit ad j b len A J).
- apply Clear;intros c k K;exact(proj2(Private c k K)b len Z). }
split.
- intros b len Piece;split;[exact(proj2(proj2(directory_piece_bounds s hp tab parts records zones Dir b len Piece)))|].
apply Clear;intros c k K;destruct Piece as[T|[(A & ->)|(ad & j & A & Slot & ->)]].
+ refine(account_table_piece_apart s hp tab _ _ parts b len c k Accounts T _).
destruct K as[P|(ad & r & V & W)];[now left|right;right;exists ad,r;auto].
+ exact(proj1(Private c k K)b A).
+ destruct(catalog_header_cover s hp parts records zones ad j b Lists A Slot)as(p & n & Q & L & U).
pose proof(proj2(Private c k K)p n (ex_intro _ ad (ex_intro _ j(conj A Q))))as Away.
unfold segment_apart in *;lia.
- split.
+ intros r Name Ready b len B.
destruct(Sep b len (Ind hp r H Ready (or_intror Name) b len B))as(_ & _ & End & Regions & Rows).
split;[exact End|apply Clear];intros c k [P|(ad & v & V & W)].
* exact(Regions c k P).
* exact(proj1(Rows ad v V)c k W).
+ intros ad A k;refine(resident_list_enlarge s (zones ad k) _ ad _ _ _ (At ad A k)).
intros b len Z;apply Zone;exists ad,k;auto.
Qed.
End Qz35e2.

Module Qz35e3.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz14e6 Qz14e7 Qz14be Qz1428 Qz681 Qz67a Qz186 Qz5c5 Qz17c Qz680 Qz183 Qz162 Qz67b Qz13de Qz46 Qzdb Qz1 Qz67d Qz1431.

Open Scope N_scope.


Import Qz154f Qz35dd Qz35e2 Qz35da Qz35db Qz35ce Qz2b73 Qz2ba7 Qz2b68 Qz1654 Qz2b67 Qz1a0b Qz164e Qz164a Qz19d1 Qzc2d Qz13e7 Qz1430 Qz9f7 Qz9fd Qz5 Qz50 Qz3497.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The directory locations can be recovered from its five header
   fields without assuming the account records themselves are frozen. *)
Lemma recorded_table_piece (s t:S)hp top tab segments more records zones registry R X b len:
accounts_inv s hp tab registry R X ->
catalog_directory s hp tab segments records zones ->
owns_kept (scan_private s hp tab registry R X) s t ->
directory_table_piece t top tab 20 24 more b len ->
directory_table_piece s hp tab 20 24 segments b len.
Proof.
intros Ac Dir Same Table.
pose proof Dir as(_ & _ & _ & _ & Index & _).
destruct(directory_index_layout s hp tab segments records Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
assert(Head:directory_table_piece s hp tab 20 24 segments tab 88).
{ exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep (or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off).
{ intros off Off;unfold gas_cell;apply(Same tab 88);[exact(scan_directory_piece s hp tab registry R X segments tab 88 Ac Head)|];unfold contained_word.
pose proof(directory_piece_bounds s hp tab segments records zones Dir tab 88 (or_introl Head))as(_ & _ & Fit).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' & ns' & ord' & pos' & cap' & Layout' & End' & _ & Cap' & _ & Piece).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Layout' as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite (Header 32) in Keys' by lia.
rewrite (Header 40) in Nodes' by lia.
rewrite (Header 48) in Order' by lia.
rewrite (Header 80) in Cap' by lia.
rewrite Keys in Keys';injection Keys' as <-.
rewrite Nodes in Nodes';injection Nodes' as <-.
rewrite Order in Order';injection Order' as <-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
Qed.
End Qz35e3.

Module Qz35e4.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz35d5 Qz2b91 Qz3498 Qz9ec.

Import Qz35db Qz35e0 Qz2b73 Qz2ba7 Qz327d Qz32ac Qz1430.

Import Qz35e1 Qz166d Qzefa Qz1444 Qz35cb.

Lemma storage_at_builder (sys before b:S) p bs tx arr oldX msg fence first owns:
heap_ptr_at sys tx ->code sys=guest_table ->reached body sys p before ->
state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->
runtime_tables_owning b bs tx msg fence first owns ->
storage_index_origin sys b /\ named_storage_index_covered b oldX.
Proof.
intros HP Code Site Frame Through (ix & Name & Size & Ready & Clear & Floor & Covered)
(top & old & fresh & warm & Ptr & _ & _ & _ & F & G & H & I & _).
assert(Dom:memaddrs b=memaddrs sys)by exact(eq_trans(f_equal(fun x=>memaddrs x)Frame)(reached_domain _ _ _ _ Site)).
assert(Byte:be b=be sys)by exact(eq_trans(f_equal(fun x=>be x)Frame)(reached_be _ _ _ _ Site)).
assert(Key:FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix))).
{ change(FLOOKUP(globals(state_frame b))(builder_index_name true)=Some(ValWord(table_address ix))).
rewrite Frame;exact(eq_trans(proj1(system_reached_builder_globals sys before p Code Site)) Name). }
assert(Live:instance_ready b top ix).
{ pose proof Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(table_contents_frame sys b tx top _ _ _ (table_lanes ix) _
Contents ltac:(lia) Width eq_refl Dom Byte _)))).
intros c len a Part Cell.
pose proof(proj1(instance_span sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Through ix Clear c len Part ltac:(lia) a Cell)). }
split;[exact(storage_index_origin_from_row sys b tx top ix HP Name Ready Key Live)|].
intros hp q _ Named R;rewrite Key in Named;injection Named as Same.
rewrite <-(reusable_address_unique b top hp ix q (fresh_instance_is_reusable b top ix Live)
(fresh_instance_is_reusable b hp q R) Same);exact Covered.
Qed.
End Qz35e4.

Module Qz35e5.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz35d5 Qz2b91 Qz3498 Qz9ec.

Import Qz35db Qz35e0 Qz2b73 Qz2ba7 Qz327d Qz32ac Qz1430.

Import Qz35e1 Qz35e4 Qz35cb.

Definition scan_without_index_origin (b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
storage_index_protected b bs tx buf arr /\message_warm_order b msg /\named_builder_indices_apart b /\

account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .


(* The stored index can be added to the reservation set after the other
   writers have been classified. Every segment is an old reservation,
   and even the last relocated array precedes the new packet. *)
Theorem reserve_saved_index (sys before b:S) p bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX:
heap_ptr_at sys tx ->code sys=guest_table ->reached body sys p before ->
state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->w2n tx<=w2n packet ->
scan_without_index_origin b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
current_reservations sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP Code Site Frame Through Saved Low (X & P & W & A & Work & Scan).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
destruct(storage_at_builder sys before b p bs tx arr oldX msg fence first owns HP Code Site Frame Through Saved (proj1 Scan))
as(Origin & Covered).
set(Y:=fun c k=> X c k \/exists h ix,heap_ptr_at b h /\
FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
instance_ready b h ix /\instance_segments ix c k).
exists Y;refine(conj P(conj W(conj A(conj Origin(conj _ (conj _ _)))))).
- intros h ix H N R c k Part;right;exists h,ix;auto.
- destruct Work as((Block & Mark) & Buf & Prefix & Index & Look).
refine(conj(conj(or_introl Block) _)(conj(or_introl Buf)(conj(or_introl Prefix)(conj _ _)))).
+ intros h r H R Name c k Part;left;exact(Mark h r H R Name c k Part).
+ intros h r H R Name c k Part;left;exact(Index h r H R Name c k Part).
+ intros h old fresh warm H Bl Tr Msg Group a Cell.
destruct(Look h old fresh warm H Bl Tr Msg Group a Cell)as(c & k & J & Word).
exists c,k;exact(conj(or_introl J)Word).
- destruct Scan as(Runtime & top & parts & records & zones & old & fresh & index & H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & Q & T & U &
(Heat & Reserve & Named) & IX).
split;[exact Runtime|exists top,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[refine(conj Heat(conj _ Named))|exact IX].
intros c k [Part|(h & ix & Ptr & Name & Ready & Part)];[exact(Reserve c k Part)|].
pose proof(Covered h ix Ptr Name Ready c k Part)as Old.
destruct(Origin h ix Ptr Name Ready)as(h0 & Start & _ & Base & _ & Wide & Live).
unfold heap_ptr_at in HP,Start,H,Ptr;rewrite HP in Start;injection Start as <-.
rewrite H in Ptr;injection Ptr as <-.
pose proof(table_contents_segments sys tx _ _ _ _ Live Base Wide c k Part)as(Beg & Size & End).
split;[exact Beg|split;[exact Size|split;[exact(proj2(instance_span b top ix c k Ready Part))|]]].
split;[left;lia|right;exists c,k;auto using N.le_refl].
Qed.
End Qz35e5.

Module Qz35e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz993 Qz154e Qz3 Qz1edc Qz1 Qz17 Qz1736 Qz1562 Qz3498 Qz314f Qz5 Qz2a19 Qz9fd Qz9ec Qz1654 Qz162 Qz1175 Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1553 Qzf0b Qz1a40 Qz1a29 Qz1a20 Qz19b6 Qz13e7 Qz1a33 Qz1a38 Qz1a3f Qz2b90 Qzefa Qz35e4 Qz35da.

(* The old block rows can move during the call. The newer transaction
   rows begin above every saved storage segment. *)
Lemma protect_reentered_index (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ix:
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
88<=w2n bs ->account_snapshot sys b bs tx ->transaction_fields_after_record b tx ->
target_clear sys bs tx arr ix ->w2n arr+128<=w2n(table_address ix) ->
apart_from(fun p len=>p=buf /\len=64)ix ->
(forall h q,heap_ptr_at b h ->FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address q)) ->
instance_ready b h q ->q=ix) ->
storage_index_protected b bs tx buf arr.
Proof.
intros (_ & top & os & rs & zs & old0 & fresh0 & index & Ptr & _ & Rows & _ & _ & Strong & _)
Small Snap Fields (Span & _ & _ & Block) Low Buf Unique hp old fresh q H Bl Tr Ready Name R.
specialize(Unique hp q H Name R);subst q.
refine(conj Low(conj _ Buf)).
intros p len c k [(-> & ->)|[(-> & ->)|(r & I & Part)]] Seg.
- left;specialize(Span c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
- right;specialize(Span c k Seg);lia.
- apply in_app_or in I as[J|J].
+ assert(Old:forall r,List.In r old0 ->instance_ready b top r)
by(intros a A;exact(Strong a(in_or_app _ _ _(or_introl A))(or_introl A))).
pose proof(reusable_bound_rows_agree b hp top bs _ _ _ Bl Rows
(fun a A=>Ready a(in_or_app _ _ _(or_introl A)))
(fun a A=>fresh_instance_is_reusable b top a (Old a A)))as Eq;subst old.
exact(Block b Snap top old0 Rows Old r J p len c k Part Seg).
+ destruct(forall2_in_right _ _ _ _ Tr J)as(spec & Member & (_ & Slot) & _).
pose proof(Fields spec (table_address r) Member Slot).
pose proof(reusable_segment_above_address b hp r p len
(Ready r(in_or_app _ _ _(or_intror J)))Part).
specialize(Span c k Seg);right;lia.
Qed.
End Qz35e6.

Module Qz35e7.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz14e6 Qz14e7 Qz14be Qz1428 Qz681 Qz67a Qz186 Qz5c5 Qz17c Qz680 Qz183 Qz162 Qz67b Qz13de Qz46 Qzdb Qz1 Qz67d Qz1431.

Open Scope N_scope.


Import Qz154f Qz35dd Qz35e2 Qz35da Qz35db Qz35ce Qz2b73 Qz2ba7 Qz2b68 Qz1654 Qz2b67 Qz1a0b Qz164e Qz164a Qz19d1 Qzc2d Qz13e7 Qz1430 Qz9f7 Qz9fd Qz5 Qz50 Qz3497.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35e3 Qz1a25 Qz14ef Qz14f3 Qz1a2c Qz1a33.

Definition away_index ix (b:word 64) len :=
forall c k,instance_segments ix c k ->segment_apart b len c k.

(* Freeze the directory and its live list allocations against the saved
   storage index. This property can be transported by the same driver
   as the private registry read bound. *)
End Qz35e7.

Module Qz35e8.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz35d5 Qz2b91 Qz3498 Qz9ec.

Import Qz35db Qz35e0 Qz2b73 Qz2ba7 Qz327d Qz32ac Qz1430.

Import Qzefa Qz1444 Qz18a4 Qz1757 Qz2b67 Qz35e7 Qz2f5 Qz1a33 Qz166d.

(* Read back the account-index header below the transaction. This
   argument needs no equality between the heaps at the two sites. *)
Theorem published_account_area (sys x tailfin before b:S) p site bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first owns area:
code sys=guest_table ->reached body sys p before ->reached body sys site x ->
registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) ->
history_reads_within x dir (bounded_reads area tx) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
forall hp ac,heap_ptr_at b hp ->FLOOKUP(globals b)(builder_index_name false)=Some(ValWord(table_address ac)) ->
instance_ready b hp ac ->forall c k,instance_segments ac c k ->area c k.
Proof.
intros C At Visit (_ & h & parts & records & zones & old & fresh & index & H & _ & _ & _ & _ & _ & _ & N & _ & _ & R & _)
(top & ps & rs & zs & (Ptr & _) & _ & Read & _) Past (_ & _ & _ & Write & _) Frame Low Fit hp ac HP Name Ready.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct system_account_index_name as(Closed & Check).
assert(Key:FLOOKUP(globals b)(builder_index_name false)=FLOOKUP(globals x)(builder_index_name false)).
{ rewrite (f_equal (@globals 64 HostMemory.HostMemory)Frame:globals b=globals before).
exact(eq_trans(proj2(reached_keeps_key _ _ Closed _ _ _ _ C Check At))
(eq_sym(proj2(reached_keeps_key _ _ Closed _ _ _ _ C Check Visit)))). }
rewrite Key,N in Name;injection Name as Same.
specialize(Read index N R).
assert(Word:forall i,i<=80 ->gas_cell b (table_address index)i=gas_cell x (table_address index)i).
{ intros i Bound;unfold gas_cell.
assert(Seg:instance_segments index (table_address index) 88)by(left;auto).
pose proof(proj1(Read _ _ Seg))as End.
pose proof(proj1 R)as Base;change(2701131776<=w2n(table_address index))in Base.
rewrite(f_equal(fun z=>memory z ((table_address index+n2w i)%w))Frame :
memory b ((table_address index+n2w i)%w)=memory before ((table_address index+n2w i)%w)).
rewrite Write.
- apply(Past (table_address index) 88 _ ltac:(lia) ltac:(lia) End).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia. }
assert(Eq:read_table_instance b (table_address index)=index).
{ rewrite <-(read_reusable_instance x h index (fresh_instance_is_reusable x h index R))at 2.
unfold read_table_instance,read_table_word;now rewrite !Word by lia. }
rewrite Same,(read_reusable_instance b hp ac (fresh_instance_is_reusable b hp ac Ready)) in Eq;subst ac.
intros c k Sg;exact(proj2(Read c k Sg)).
Qed.
End Qz35e8.

Module Qz35e9.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz35d5 Qz2b91 Qz3498 Qz9ec.

Import Qz35db Qz35e0 Qz2b73 Qz2ba7 Qz327d Qz32ac Qz1430.

Import Qz35e1 Qz35e4 Qz35cb.

Import Qz35e5 Qz35e6 Qz35e7 Qz35e8 Qz18a4 Qzefa Qz1444.

Definition scan_local_inputs (b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
message_warm_order b msg /\
account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .



Theorem current_from_saved_storage (sys x tailfin before b:S) p site bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX ext:
heap_ptr_at sys tx ->code sys=guest_table ->reached body sys p before ->reached body sys site x ->
state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->
88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet (w2n stop-w2n packet) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
account_snapshot sys b bs tx ->transaction_fields_after_record b tx ->
(forall area,history_read_seed sys (bounded_reads area) ->history_reads_within x dir area) ->
(forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys tx ix ->apart_from(fun c len=>c=buf /\len=64)ix /\
history_read_seed sys (bounded_reads (bounded_reads (away_index ix) tx))) ->
scan_local_inputs b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
current_reservations sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index (X & Warm & Work & Scan).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
refine(reserve_saved_index sys before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX
HP C At Frame Through Saved Low _).
pose proof(proj1(storage_at_builder sys before b p bs tx arr oldX msg fence first owns HP C At Frame Through Saved (proj1 Scan)))as Origin.
destruct Saved as(ix & Name & Size & R & Clear & Floor & _).
destruct(Index ix Name R)as(Buf & Seed).
assert(Unique:forall h q,heap_ptr_at b h ->FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address q)) ->
instance_ready b h q ->q=ix).
{ intros h q Ptr Key Live;destruct(Origin h q Ptr Key Live)as(top & _ & N & I).
rewrite Name in N;injection N as Same.
exact(reusable_address_unique sys top tx q ix (fresh_instance_is_reusable sys top q I)
(fresh_instance_is_reusable sys tx ix R)(eq_sym Same)). }
exists X;refine(conj _ (conj Warm(conj _ (conj Work Scan)))).
- exact(protect_reentered_index sys b bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ ix
Scan Small Snap Fields Clear Floor Buf Unique).
- intros h ac st Ptr Ac St Live Ready.
specialize(Unique h st Ptr St Ready);subst st.
intros c k d len Part Seg.
exact(published_account_area sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
ext (away_index ix) C At Visit Reg (Reads _ Seed) Past Publish Frame Low Fit h ac Ptr Ac Live c k Part d len Seg).
Qed.
End Qz35e9.

Module Qz35ea.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz35d5 Qz2b91 Qz3498 Qz9ec.

Import Qz35db Qz35e0 Qz2b73 Qz2ba7 Qz327d Qz32ac Qz1430.

Import Qz35e7 Qz35e8 Qz35e4 Qz2b90 Qz2b8b Qz1a34 Qz1a20 Qz2b68 Qzefa Qz1444.

(* The previous scan is the common source for both index identities.
   Use its actual catalog when seeding the driver, since the predicate
   describing the protected regions need not be unique. *)
End Qz35ea.

Module Qz35eb.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz1758 Qz11fa.
Import Qzd78.
Import Qz174e Qz14bf Qz14e6 Qz14b8 Qz1429 Qz1550 Qz1750.
Import Qz67d Qz186 Qz1428 Qz63c Qz14bd Qz655 Qz67e.
Import Qz9fd Qz35e7 Qz9f7 Qz680.

Lemma index_with_peer_regions {F}(s:state 64 F)hp tab size stride parts (records:word 64->Prop) ix:
(forall p n,directory_table_piece s hp tab size stride parts p n ->away_index ix p n) ->
builder_index s hp tab size stride parts(fun _ p=>records p) ->
builder_index s hp tab size stride (fun c k=>parts c k \/instance_segments ix c k)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->gas_cell s tab 80=Word(n2w cap) ->
separated_segments parts tab stride ks ns ord cap ->separated_segments (fun c k=>parts c k \/instance_segments ix c k)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n [Q|Part];[exact(Apart q n Q)|].
assert(Flip:forall p m,table_segment tab ks ns ord cap stride p m ->segment_apart q n p m).
{ intros p m Piece;destruct(Ceiling p m (ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap
(conj Layout(conj End(conj Min(conj Installed(conj Apart Piece)))))))))) q n Part);[now right|now left]. }
unfold table_outside_segment;repeat split;apply Flip;unfold table_segment;auto 8. }
destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto))) Apart).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Nx & Twice & Min & Ak & An & Ao & End).
split.
+ exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _ (proj1(proj1 Ready)) End ltac:(lia)(proj2(proj2(proj1 Ready) 80(n2w(2*half))ltac:(auto))) Apart).
+ destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x (or_introl Q) Cell).
Qed.


Lemma directory_with_peer {F}(s:state 64 F)hp tab parts records zones ix:
catalog_directory s hp tab parts records zones ->
instance_ready s hp ix ->
(forall p n,directory_table_piece s hp tab 20 24 parts p n ->away_index ix p n) ->
catalog_directory s hp tab (fun c k=>parts c k \/instance_segments ix c k) records zones.
Proof.
intros(H & Name & Base & Bounds & Index & Lists) (Lo & _ & Wide & Live) Reads.
split;[exact H|split;[exact Name|split;[exact Base|split]]].
- intros q n [Q|Part];[exact(Bounds q n Q)|].
exact(table_contents_segments s hp _ _ _ _ Live Lo Wide q n Part).
- split;[exact(index_with_peer_regions s hp tab 20 24 parts records ix Reads Index)|].
refine(catalog_frame s s hp hp parts _ records zones Lists (N.le_refl _) _ (fun q n Q=>or_introl Q) _).
+ intros q n Q;exact(proj2(proj2(Bounds q n Q))).
+ intros q n x Q Cell;reflexivity.
Qed.
End Qz35eb.

Module Qz35ec.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz1757.


Import Qz19b6 Qz35dc Qz2b67 Qz1428 Qz35dd Qz14ef Qz14e9 Qz154e Qz14f3 Qz1a25 Qz1430 Qz14be Qz13e7.

Import Qz35e7 Qz35eb Qz14e6.
Lemma register_scan_peer {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra:word 64 -> Prop) more (others:word 64->Prop) top ix:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp _ _ _=>extra hp) ->
heap_ptr_at s top ->builder_index s top dir 20 24 more (fun _ ad=>others ad) ->
resident_reads s others (away_index ix) ->
(forall ad,others ad ->away_index ix ad 40) ->
(forall ps c k,directory_table_piece s top dir 20 24 ps c k ->away_index ix c k) ->
instance_ready s top ix ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>extra hp /\catalog_instance s hp parts records zones ix).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & H & Dir & Rows & Tx & Group & Ready & Sep & Name & Bytes & Low & Live & Apart & Away & Safe & Floor & Bound & Scan & ((Prot & Warm) & E) & IX) Hp Alt Reads Ad Pieces At.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
set(area:=away_index ix);set(extended:=fun p k=>parts p k \/instance_segments ix p k).
set(rs:=fun ad=>records ad /\others ad);set(zs:=shared_zones zones area).
assert(P:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region extended rs zs b k).
{ intros b k (Cov & Rec & Z);split;[|split].
- destruct Cov as(p & n0 & Q & Low0 & High);exists p,n0;exact(conj(or_introl Q)(conj Low0 High)).
- intros ad [A _];exact(Rec ad A).
- intros ad j p len [A _] [(q & m & Q & L & U) _].
specialize(Z ad j q m A Q);unfold segment_apart in *;lia. }
assert(Table:forall r,catalog_separates_table parts records zones r ->catalog_separates_table extended rs zs r).
{ intros r R b k K;exact(P b k (R b k K)). }
split;[exact T|exists top,extended,rs,zs,old,fresh,index].
split;[exact Hp|split].
- refine(directory_with_peer s top dir parts rs zs ix _ At (Pieces parts));apply shared_catalog.
+ exact(scan_records_meet s top dir parts records zones more others Dir Alt).
+ intros ad [_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r (Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+ destruct Floor as(L & A & Z);split;[exact L|split].
* intros ad [R _];exact(A ad R).
* intros ad j b k [R _] [(q & m & Q & B & U) _];specialize(Z ad j q m R Q);lia.
+ split;[exact Bound|split].
* destruct Scan as(B & X & C & Y & K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
* split;[|exact IX];split.
2:{ refine(conj E(conj At _)).
intros c len Seg;split;[exists c,len;split;[now right|lia]|split].
- intros ad [_ A];exact(Ad ad A c len Seg).
- intros ad j p k _ [_ (q & m & Q & L & U)].
specialize(Q c len Seg);unfold segment_apart in *;lia. }
split;[exact(P _ _ Prot)|].
destruct Warm as(W & warm & Rep & All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A & B);exact(conj A(Table r B)).
Qed.
End Qz35ec.

Module Qz35ed.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.
Import Qz1757.


Import Qz19b6 Qz35dc Qz2b67 Qz1428 Qz35dd Qz14ef Qz14e9 Qz154e Qz14f3 Qz1a25 Qz1430 Qz14be Qz13e7.


Import Qz35de Qz35df Qz2b73 Qz2ba7 Qz327d Qz32ac Qz35cf Qz151e.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35e7 Qz35ec Qz154f Qz14e6 Qz14e7.

Theorem register_published_peer (x tailfin before b:S) dir ix tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor owns (extra:word 64->Prop):
history_reads_within x dir (bounded_reads (away_index ix) tx) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
(forall h,heap_ptr_at b h ->instance_ready b h ix) ->
let bytes:=w2n stop-w2n packet in
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp _ _ _=>extra hp) ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>extra hp /\catalog_instance b hp parts records zones ix).
Proof.
intros Area Past Pub Frame Low Fit Ready bytes Scan.
pose proof Scan as(_ & hp & parts & records & zones & old & fresh & index & H & (_ & _ & _ & _ & I & _) & _).
destruct(published_resident_index x tailfin before b dir (away_index ix) tx packet stop bs pl rows n bo arr log buf msg fence first
hp parts records Area Past Pub Frame Low Fit I)as(others & Alt & Ad & Lists).
refine(register_scan_peer b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra
parts _ hp ix Scan H Alt Lists Ad _ (Ready hp H)).
intros more c k Piece.
destruct Area as(top & ps & rs & zs & D & Read & _).
destruct Pub as(_ & _ & _ & Write & _).
assert(Keep:forall p n,directory_read_piece x top dir ps rs zs p n ->
forall a,contained_word p n a ->memory b a=memory x a).
{ intros p width P a W;destruct(directory_piece_bounds x top dir ps rs zs D p width P)as(L & N & _).
pose proof(proj1(Read p width P))as U.
rewrite(f_equal(fun z=>memory z a)Frame : memory b a=memory before a).
rewrite Write;[exact(Past p width a L N U W)|].
intros i Off ->;unfold contained_word in W;rewrite frame_slot_offset in W by(pose proof(w2n_lt stop);lia);lia. }
exact(proj2(Read c k (directory_read_piece_origin x b top hp dir ps more rs zs D Keep c k (or_introl Piece)))).
Qed.
End Qz35ed.

Module Qz35ee.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz35d5 Qz2b91 Qz3498 Qz9ec.

Import Qz35db Qz35e0 Qz2b73 Qz2ba7 Qz327d Qz32ac Qz1430.

Import Qz35e1 Qz35e4 Qz35cb.

Import Qz35e5 Qz35e6 Qz35e7 Qz35e8 Qz18a4 Qzefa Qz1444.

Import Qz35e9 Qz35ed Qz32ab Qz32a9 Qz2b95 Qz32aa Qz2b72 Qz1757 Qz1a23 Qz175c Qz166d.

Definition local_workspace (b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
message_warm_order b msg /\
registered_heap b bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) /\
exists X,account_scan_workspace b bs tx buf arr msg owns X /\
forall top,heap_ptr_at b top ->registry_reservations oldX X hp0 top packet.

Theorem register_local_workspace (sys x tailfin before b:S) p bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX:
code sys=guest_table ->reached body sys p before ->state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits before dir tx ->
(forall area,history_read_seed sys (bounded_reads area) ->history_reads_within x dir area) ->
(forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys tx ix ->apart_from(fun c len=>c=buf /\len=64)ix /\
history_read_seed sys (bounded_reads (bounded_reads (away_index ix) tx))) ->
local_workspace b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
scan_local_inputs b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros Code Site Frame Through (ix & Name & Size & Ready & Clear & Floor & Covered)
Room Fit Past Pub Limits Steps Seed (Warm & (Tables & Packet) & X & Work & Reserve).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
set(bytes:=w2n stop-w2n packet).
pose proof Tables as(top & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fm & After & Bound & _).
destruct(history_limits_frame before b dir tx Frame Limits)as(Reads & h & ps & rs & zs & D & End).
pose proof(history_catalog_meet b bs pl rows n bo arr tx log buf cell dir floor packet bytes (w2n tx) (w2n fence)
Packet Reads ltac:(lia))as Together.
assert(Gap:history_zone_gap b dir fence (dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j q len R Z;specialize(End ad j q len R Z);pose proof(w2n_lt q);unfold segment_apart in *;lia. }
destruct(register_scan_from_warm_order b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
Tables (or_intror(conj eq_refl eq_refl)) ltac:(lia)
(history_bounded_scan b bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap)
(proj1 Warm)(proj2 Warm))
as(Rt & hp & parts & records & zones & old & fresh & index & H & B & C & T & E & F1 & G & I & J & K & L & M & N1 & O & Q & U & V & Heat & IX).
assert(Key:FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix))).
{ change(FLOOKUP(globals(state_frame b))(builder_index_name true)=Some(ValWord(table_address ix))).
rewrite Frame;exact(eq_trans(proj1(system_reached_builder_globals sys before p Code Site)) Name). }
assert(Live:forall u,heap_ptr_at b u ->instance_ready b u ix).
{ intros u Eq;unfold heap_ptr_at in Eq;rewrite Ptr in Eq;injection Eq as <-.
pose proof Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(table_contents_frame sys b tx top _ _ _ (table_lanes ix) _
Contents ltac:(lia) Width eq_refl (eq_trans(f_equal(fun z=>memaddrs z)Frame)(reached_domain _ _ _ _ Site))
(eq_trans(f_equal(fun z=>be z)Frame)(reached_be _ _ _ _ Site)) _)))).
intros c len a Part Cell;pose proof(proj1(instance_span sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Through ix Clear c len Part ltac:(lia) a Cell)). }
assert(Scan:registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun u _ _ _=>registry_reservations oldX X hp0 u packet)).
{ split;[exact Rt|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);exact(conj(conj Heat(Reserve hp H))IX). }
destruct(register_published_peer x tailfin before b dir ix tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns
(fun u=>registry_reservations oldX X hp0 u packet) (Steps _ (proj2(Seed ix Name Ready))) Past Pub Frame ltac:(lia) Fit Live Scan)
as(_ & u & parts' & records' & zones' & old' & fresh' & index' & H' & B' & C' & T' & E' & F1' & G' & I' & J' & K' & L' & M' & N1' & O' & Q' & U' & V' & (Heat' & Res & Cat) & IX').
exists X;refine(conj Warm(conj Work(conj Rt _))).
exists u,parts',records',zones',old',fresh',index'.
do 17(split;[assumption|]);split;[refine(conj Heat'(conj Res _))|exact IX'].
exists ix;auto.
Qed.
End Qz35ee.

Module Qz35ef.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qz1cba Qz6b5 Qz19b1 Qzc30 Qz3496 Qz2b93 Qz3497 Qz314f Qz5 Qz9fd Qz9f7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A prior inner is separate from the block rows even after read-mark
   relocation. A writer may use the snapshot at its own entry. *)
Import Qz3498 Qz1822 Qz67b Qz1654 Qz9ec.

Import Qz35d5 Qz35ce Qz3596 Qzf0b Qzd6c.

Lemma scan_word_target (sys:S) bs tx arr P:
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
clear_scan sys bs tx arr P ->
forall p n a,P p n ->contained_word p n a ->
exists q c k,target_clear sys bs tx arr q /\instance_segments q c k /\contained_word c k a.
Proof.
intros Floor Key (Bounds & Buffer & (w & prev & Cache & Gap) & Rows) p n a Piece W.
destruct(scan_window_cover P tx (fun b len J=>proj2(Bounds b len J)) Buffer p n a Piece W)
as(q & Cover & c & k & Seg & Cell).
assert(Limits:forall b len,instance_segments q b len ->
w2n arr+128<=w2n b /\24<=len /\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size & d & m & D & L & R).
specialize(Bounds d m D);lia. }
exists q,c,k;refine(conj _ (conj Seg Cell)).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m (-> & ->) Part;left;unfold receipt_region_size;specialize(Limits d m Part);lia.
- split.
+ exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Gap b len e l B E);unfold segment_apart in *;lia.
+ intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold segment_apart in *;lia.
Qed.

Theorem prior_runtime_avoids_scan (sys s:S) bs tx arr P msg fence first owns:
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
clear_scan sys bs tx arr P ->
runtime_tables_owning s bs tx msg fence first (prior_reservation sys bs tx arr owns) ->
runtime_tables_owning s bs tx msg fence first P.
Proof.
intros Low Key Clear (hp & old & fresh & warm & Ptr & A & Cap & Bl & Tx & Fm & After & Bound & B & T & O & F & W & Group & Nd & _).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Nd|intros p n Part;pose proof(proj1 Clear p n Part)as Span;lia]].
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Sep);split;[exact Ready|].
intros p n c k Part Seg.
pose proof(proj1 Clear p n Part)as Span.
assert(Positive:0<k).
{ destruct Ready as(_ & _ & Stride & _).
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];nia. }
apply covered_segment_clear;[lia|exact Positive|].
intros a Cell.
destruct(scan_word_target sys bs tx arr P Low Key Clear p n a Part Cell)as(q & d & m & Good & Piece & Inside).
specialize(Sep d m c k (or_intror(ex_intro _ q(conj Good Piece))) Seg).
unfold contained_word in Inside;unfold segment_apart in *;lia.
Qed.
End Qz35ef.

Module Qz35f0.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35ef Qzd6c Qz889 Qz1a59 Qz1553 Qz1967 Qzefa Qz1444 Qzd63 Qz1a0b Qz1a02.

(* A runtime table segment is usable whenever it avoids the archived
   directory and vectors and the packet that is about to be written. *)
Definition available (P:word 64->N->Prop) (packet hp:word 64) (b:word 64) n:=
88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\segment_apart b n packet 96 /\avoids_scan P b n.

Theorem runtime_available (s:S) bs tx msg fence first owns P (packet hp:word 64) bytes:
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first P ->
owns packet bytes ->96<=bytes ->heap_ptr_at s hp ->
(forall r,List.In r [bs;tx;msg] ->forall n,(r=bs /\n=80) \/ (r=tx /\n=72) \/ (r=msg /\n=176) ->
available P packet hp r n) ->
covers_runtime_lookup s bs tx msg owns (available P packet hp) /\
(forall top r,heap_ptr_at s top ->reusable_instance_ready s top r ->
gas_cell s tx 40=Word(table_address r) \/gas_cell s bs 72=Word(table_address r) ->
forall c k,instance_segments r c k ->available P packet hp c k).
Proof.
intros R Q Packet Size Ptr Cells.
destruct(join_reservations s bs tx msg fence first owns P R Q)
as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as ->.
assert(Cover:forall r,List.In r((os++fs)++ws) ->forall c k,instance_segments r c k ->available P packet hp c k).
{ intros r I c k Part;destruct(proj1 G r I)as(Live & Apart).
destruct(inner_segment_span s hp r c k Live Part)as(A & W & E).
pose proof(proj1 Live)as Lo;change(2701131776<=w2n(table_address r))in Lo.
unfold available;split;[lia|split;[exact W|split;[exact E|split]]].
- specialize(Apart packet bytes c k (or_introl Packet) Part);unfold segment_apart in *;lia.
- intros p n Z;destruct(Apart p n c k (or_intror Z) Part);[now right|now left]. }
split.
- intros top old fresh warm P0 L1 L2 L3 Gr a Cell.
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s top hp bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s top hp tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s top hp msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm.
destruct Cell as[C|[C|[C|(r & c & k & J & Seg & C)]]].
+ exists bs,80;exact(conj(Cells bs ltac:(cbn;auto) 80 ltac:(auto)) C).
+ exists tx,72;exact(conj(Cells tx ltac:(cbn;auto) 72 ltac:(auto)) C).
+ exists msg,176;exact(conj(Cells msg ltac:(cbn;auto) 176 ltac:(auto)) C).
+ exists c,k;exact(conj(Cover r J c k Seg)C).
- intros top r Ht Ready [Tx|Block].
+ destruct(source_forall2_left _ _ _ Tr (Build_record_table 40 52 56 8) ltac:(cbn;auto 8))
as(q & I & (_ & Slot) & _).
change(gas_cell s tx 40=Word(table_address q))in Slot;rewrite Tx in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;exact I).
rewrite(reusable_address_unique s top hp r q Ready (proj1(proj1 G q J))Eq);exact(Cover q J).
+ destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Slot) & _).
change(gas_cell s bs 72=Word(table_address q))in Slot;rewrite Block in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact I).
rewrite(reusable_address_unique s top hp r q Ready (proj1(proj1 G q J))Eq);exact(Cover q J).
Qed.
End Qz35f0.

Module Qz35f1.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35ef Qzd6c Qz889 Qz1a59 Qz1553 Qz1967 Qzefa Qz1444 Qzd63 Qz1a0b Qz1a02.


Import Qz35f0.

Theorem scan_available (s:S) bs tx msg fence first owns P (packet hp buf arr old:word 64) bytes:
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first P ->
owns packet bytes ->96<=bytes ->heap_ptr_at s hp ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->
88<=w2n buf ->w2n buf+64<=w2n tx ->avoids_scan P buf 64 ->
(forall c len,P c len ->w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx) ->
(forall top r,heap_ptr_at s top ->instance_ready s top r ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->
forall b len,instance_segments r b len ->available P packet hp b len) ->
account_scan_workspace s bs tx buf arr msg owns (available P packet hp) /\
forall top,heap_ptr_at s top ->registry_reservations (avoids_scan P) (available P packet hp) old top packet.
Proof.
intros R Q Own Size Ptr Lo BsKey Key Arr Room Buf End Keep Band Named.
pose proof R as(h & _ & _ & _ & H & _ & _ & Bt & Tf & Fm & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Cap:w2n packet+bytes<=w2n hp).
{ destruct R as(y & os & fs & ws & Y & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Y;rewrite Ptr in Y;injection Y as <-;exact(proj2(proj2(Bounds packet bytes Own))). }
assert(Prefix:forall (b:word 64) n,88<=w2n b ->24<=n ->w2n b+n<=w2n arr+128 ->
available P packet hp b n).
{ intros b n L W E;unfold available,segment_apart;repeat split;try lia;try (left;lia).
intros p k K;destruct(Band p k K)as(A & _);left;lia. }
assert(Suffix:forall (b:word 64) n,w2n tx<=w2n b ->24<=n ->w2n b+n<=w2n packet ->
available P packet hp b n).
{ intros b n L W E;unfold available,segment_apart;repeat split;try lia;try (left;lia).
intros p k K;destruct(Band p k K)as(_ & _ & A);right;lia. }
destruct(runtime_available s bs tx msg fence first owns P packet hp bytes R Q Own Size Ptr
ltac:(intros b _ n [(-> & ->)|[(-> & ->)|(-> & ->)]];[apply Prefix|apply Suffix|apply Suffix];lia))
as(Look & Tables).
split.
- unfold account_scan_workspace;split.
+ split;[apply Prefix;lia|intros top r Ht Ready Hit;exact(Tables top r Ht Ready (or_introl Hit))].
+ split;[unfold available,segment_apart;repeat split;try lia;try (left;lia);exact Keep|].
split;[apply Prefix;change (w2n(n2w 88:word 64)) with 88;lia|].
split;[|exact Look].
intros top r Ht Ready [Hit|Name].
* exact(Tables top r Ht (fresh_instance_is_reusable s top r Ready) (or_intror Hit)).
* exact(Named top r Ht Ready Name).
- intros top T;unfold heap_ptr_at in T;rewrite Ptr in T;injection T as <-.
intros b n (L & W & E & Sep & Safe);refine(conj L(conj W(conj E(conj Sep _)))).
right;exists b,n;repeat split;try lia;exact Safe.
Qed.
End Qz35f1.

Module Qz35f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd6b Qzd62 Qzd68 Qz1713 Qz1757 Qz11fa Qz19a2 Qz26aa Qz26ae Qz155e Qz50 Qz32a9 Qz32ab Qzf0b Qz9fd Qz211a Qz179f Qz162 Qz2a94 Qz18b3.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35ef Qz3596 Qz35d5 Qz32ac Qz1a59 Qz18a4 Qz9ec.

Lemma publish_prior_runtime (sys x tailfin before b:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first
(prior_reservation sys bs tx arr owns) packet (w2n stop-w2n packet) ->
preserves_reservations x tailfin bs tx msg fence first ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
clear_scan sys bs tx arr P ->
runtime_tables_owning b bs tx msg fence first owns /\
runtime_tables_owning b bs tx msg fence first P.
Proof.
intros owns (R & _) Pass (Tables & Db & Bb & Keep & Keys) Frame Msg Len Low Key Clear.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & BL & TL & MF & _).
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
set(ext:=prior_reservation sys bs tx arr owns).
pose proof(publish_runtime_tables tailfin before bs tx msg fence first ext packet (w2n stop-w2n packet)
(Pass ext R) (or_introl(or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) Msg Fit
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Db Bb Keep)as Eb.
pose proof(runtime_tables_frame before b bs tx msg fence first ext Frame Eb)as Final.
split;[|exact(prior_runtime_avoids_scan sys b bs tx arr P msg fence first owns Low Key Clear Final)].
destruct Final as(h & old & fresh & warm & Ptr & A & Cap & B & T & F & M & End & Bs & Ts & Bl & Tr & W & (Group & Apart) & Nd & Bounds).
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Apart]|split;[exact Nd|intros c k J;exact(Bounds c k(or_introl J))]].
intros r I;destruct(Group r I)as(Live & Sep);split;[exact Live|].
intros c k p len J;exact(Sep c k p len(or_introl J)).
Qed.
End Qz35f2.

Module Qz35f3.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz2b91 Qz9ec.

Import Qz35db Qz35e0 Qz2b73 Qz2ba7 Qz327d Qz32ac Qz1430.

Import Qz35e1 Qz35e4 Qz35cb.

Import Qz35e5 Qz35e6 Qz35e7 Qz18a4 Qzefa Qz1444.

Import Qz35e9 Qz35ed Qz32ab Qz32a9 Qz2b95 Qz32aa Qz2b72 Qz1757 Qz1a23 Qz166d.


Import Qz35f0 Qz35f1 Qz35ef Qz35ee Qz35f2 Qz3572 Qz26a7 Qz35e3 Qz2b77 Qz3498 Qz35d5 Qz3279 Qz35e8 Qz9f7 Qz175c Qz1a59 Qz1a33 Qz3596 Qz1a20 Qz2b67.
End Qz35f3.

Module Qz35f4.
Import Qz2b8e Qz2b8f.
Import Qz3591.
Import Qz34cd.
Import Qz2b72 Qz26aa.
Import Qz34aa.
Import Qz2b7d.
Import Qz3498 Qz9ec.
Import Qzc2d Qz2a9d.
Import Qz3497 Qz314f Qz46.
Import Qz34ab.
Import Qz3147.
Import Qz3145.
Import Qz3146 Qz2a19.
Import Qz3144.
Import Qz9f7.
Import Qz2ba3 Qz146a.
Import Qz3261 Qz18b3 Qzf0b.
Import HostMemory.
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
Import lemmas.
Import Parameters.

Import Qzd6b Qz1cba Qz2692 Qz25eb Qz29d Qz13e7 Qz13e5 Qzd62 Qz266e Qz146a Qz3 Qz1 Qz164e Qzd68 Qz1713 Qz436 Qz2a74 Qz1158 Qz18b4 Qz19bb Qz1a38 Qz1a3f Qz11fa Qzdfe Qz19a2 Qz9e3 Qz60f Qz164a Qz7e Qz12f9 Qz50 Qz2b97 Qz2e71 Qz32a4 Qz34c3 Qz34c8 Qz32a9 Qz32e5 Qz34c9 Qz32b0 Qz3499 Qz32ac Qz2ba3 Qz32ad Qz349c Qz30f3 Qz314d Qz19b6 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz1a11 Qz19d1 Qz1a29 Qz1a40 Qz26ba Qz211a Qz26b7 Qz1599 Qz19ae Qz5f6 Qz5f5 Qz1a33 Qz162 Qz1175 Qz1830 Qz1a25.
Import Qz34ca Qz34cb Qz2b8d Qz3491 Qz3496 Qz1cb6 Qz2f5 Qz19d Qz1a3 Qz22 Qz17 Qzc30 Qzdb Qz19b1 Qz1654 Qz6b0 Qz6b5.
Import Qz34cc Qz32e4 Qz32a3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3592 Qz35cc Qz35cd Qz35d0 Qz35cf Qz14be Qz14e6 Qz19b6 Qz19d1 Qz1a29 Qz1a11 Qz14ef.

Import Qz35ce Qz35d1.

Import Qz156d Qz2f5 Qz13e5 Qz1427 Qz17c9 Qz1c8 Qz50.

Import Qz35d2 Qz35da Qz2b91 Qz9ec.

Import Qz35db Qz35e0 Qz2b73 Qz2ba7 Qz32ac Qz1430.

Import Qz35e1 Qz35e4 Qz35cb.

Import Qz35e5 Qz35e6 Qz35e7 Qz18a4 Qzefa Qz1444.

Import Qz35e9 Qz35ed Qz32ab Qz32a9 Qz2b95 Qz32aa Qz2b72 Qz1757 Qz1a23 Qz166d.


Import Qz35f0 Qz35f1 Qz35ef Qz35ee Qz35f2 Qz3572 Qz26a7 Qz35e3 Qz2b77 Qz3498 Qz35d5 Qz3279 Qz35e8 Qz9f7 Qz175c Qz1a59 Qz3596 Qz1a20 Qz2b67.


Import Qz30f3 Qz1443 Qz14f7 Qz2ba8 Qz2b97 Qz19b1 Qz1822 Qz1a33 Qz3497 Qz34e2 Qz34ab Qz327d.

(* The account index itself is a permitted preservation target. Its
   header suffices to identify any ready instance at the next builder. *)
End Qz35f4.

Module Qz35f5.
Import Qz3485.
Import Qz3424.
Import Qz3421.
Import Qz3420.
Import Qz3313.
Import Qz2b91 Qz2b8f.
Import Qz3592.
Import Qz2b72 Qz1550.
Import Qz3593.
Import Qz34aa.
Import Qz3594 Qz3279 Qz3490 Qz2b73 Qz2ba7 Qz19b6 Qz26aa.
Import Qz1175 Qz175e Qz6b0.
Import Qz3595.
Import Qz327d.
Import Qzf Qz3596 Qzf0b Qz2e8e Qz67e Qz3031 Qz2d9a Qzf43 Qz1a59.
Import Qz3498 Qz1654 Qz9fd.
Import Qz359a.
Import Qz359b.
Import Qz34dd.
Import Qz34dc.
Import Qz34ce Qz34cf Qz2ff.
Import Qz3150 Qz314f Qz32ac.
Import Qzdb Qz2ba3 Qz146a.
Import Qz2b93.
Import Qz2b90 Qz2b8c.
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
Import Qz1444 Qz1edc Qz359c Qz359d Qz26eb Qzd6b Qz1cba Qz2692 Qzcdb Qz13e7 Qz13e5 Qzd62 Qzf0a Qz3 Qz1 Qz18f8 Qz14f7 Qzce6 Qz437 Qzd68 Qz436 Qz46 Qz1c6 Qzd8a Qz22 Qz31c Qzce5 Qz19bb Qz1837 Qzced Qz17 Qz946 Qz2a3 Qzdfe Qz9e3 Qz2c4 Qz18d2 Qz60f Qz1911 Qzd8e Qz19d Qz7e Qz50 Qz10dc Qz32a3 Qz35b0 Qz35b9 Qz34e2 Qz34cd Qz35ba Qz32e5 Qz35cb Qz30fd Qz32e4 Qz3238 Qz3031 Qz3033 Qz2d9a Qz18a4 Qzd77 Qz1e18 Qz322 Qz4b9 Qz463 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz2cd Qz9ec Qz112f Qz156d Qz1f54 Qz1599 Qz5f6 Qz2dc2 Qz5f5 Qz162 Qz112e Qz189c Qz1551.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The residual writer proofs receive the actual launch, driver and
   incorporation witnesses together, including the registered packet. *)
Import Qz3492.
Import Qz35db Qz35ce Qz35d5 Qz35da Qz32b0 Qz2b97 Qz2e71 Qz32ad Qz1a59.

Import Qz35e3 Qz35e9 Qz35ea Qz2b90 Qz13c1.

Import Qz35ee Qz35e4 Qz35e7 Qz35e1 Qz3498 Qz1a29 Qz35cb Qz2b73 Qz2ba7 Qz32a9 Qz162.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem current_from_workspace (sys x tailfin before b:S) p site bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX ext:
heap_ptr_at sys tx ->code sys=guest_table ->reached (function_body guestFn_process_unchecked_system_transaction) sys p before ->reached (function_body guestFn_process_unchecked_system_transaction) sys site x ->
state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->
88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet (w2n stop-w2n packet) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
account_snapshot sys b bs tx ->transaction_fields_after_record b tx ->
(forall area,history_read_seed sys (bounded_reads area) ->history_reads_within x dir area) ->
(forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys tx ix ->apart_from(fun c len=>c=buf /\len=64)ix /\
history_read_seed sys (bounded_reads (bounded_reads (away_index ix) tx))) ->
history_scan_limits before dir tx ->w2n msg+176<=w2n packet ->
local_workspace b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
current_reservations sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index Limits Room Rest.
exact(current_from_saved_storage sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ext
HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index
(register_local_workspace sys x tailfin before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX
C At Frame Through Saved Room Fit Past Publish Limits Reads Index Rest)).
Qed.

Import Qz35f3 Qz35f4 Qz19a2 Qz1757 Qz35ce Qz35f2 Qz18a9.
End Qz35f5.

Module Qz35f6.
Import Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd6b Qzd62 Qzdb Qz1 Qz18f8 Qzd68 Qz1853 Qz2d66 Qz22 Qz17 Qz4b8 Qz1fe9 Qzdc9 Qz2d68 Qz3a5 Qz1740 Qz1e1f Qz2dca Qz2dc9 Qz2ff Qz60f Qz7e Qz355d Qz355f Qz3578 Qz355e Qz2dd2 Qz1822 Qz18be Qzd77 Qz19b Qz5 Qz1d Qz9ec Qz162 Qz173e Qz1852 Qz18ad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz3579 Qz18bb Qz2f5 Qz99a Qzfd7 Qzd59 Qz19ac Qzf0b.

Import alignment.

Import HostMemory.
Import Qz357a Qz32a3 Qz3560 Qz356a Qz329b Qz329d Qz436.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1d Qz19d Qz1a3 Qz50 Qz1 Qz3a5 Qz249 Qz1740 Qz18b8 Qz18bb Qz18bc Qzd6b Qzf0b Qzd77 Qzd68 Qz4b8 Qz4d6 Qzd62 Qz156d Qz1551 Qz1757 Qz1552 Qz1599 Qzd5c Qzd63 Qzd54 Qzd64 Qz39b Qzde9 Qz162 Qz7e Qz9ec Qzd57 Qzdb Qz184e Qz173e Qzcef Qz2a3 Qz14f7.
Import Qz1822 Qz46 Qz6b7 Qz9ff Qz22 Qz19b.
Import Qz17 Qz2ff Qz1a2 Qz4b Qz630.
Import Qz18bd Qz18a9.
Import Qz67b Qz13e7.
Open Scope N_scope.


Import Qz357b Qz3385 Qz3384 Qz1559 Qz33a5 Qzd88 Qz260e Qz33a8.
Section Children.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) ->
(forall p z,reached process_body en p z ->creation_journal_names z log) ->
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1d.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
process_cache_exit start mid bs arr tx msg fence first packet.

Definition creation_cache_child (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz1d.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->

table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->
creation_cache route bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start route bs arr tx msg fence first packet ->
entry_cache start last bs arr.


Definition wrapper_cache_children site ls ret val:=
payment_children_for start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
creation_cache site bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start entry bs arr ->
(sourceBase<=w2n ptr ->process_cache_child entry msg tx log buf dir floor fence first owns) /\
(ptr=n2w 0 ->creation_cache_child entry msg tx log buf dir floor fence first owns)).

Theorem wrapper_children_cache site ls ret val:
mapped start ->wrapper_cache_children site ls ret val ->
wrapper_cache_cases start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros M Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache)as(Process & Create).
destruct Layout as(Named & Region & Cell & Low & _ & _ & _ & _ & Cat).
assert(Visit:reached Qz1d.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(message_buffer_allocated s ret val (proj1 Ms) Run)as(packet & -> & Hp & _).
assert(Origin:forall p en,reached message_wrapper s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct(payment_registered_route s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route & last & stop & To & End & Frame & Msg & Target & Out & Room & Span & Heap & Keys & Globals & Init).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Visit To)as AtRoute.
destruct(packet_cache_seed start s route bs pl rows n bo arr tx log buf msg fence first packet stop owns
(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
Cache Tables (fun b len Own=>or_introl(or_introl Own)) Heap Span
(Globals (strlit "ws") ltac:(unfold storage_globals;cbn;tauto)))as(Placed & ColdCache).
destruct Low as[->|Low].
- apply(entry_cache_frame start last ret bs arr Frame).
exact(Create eq_refl route last packet stop (Origin _ _ To) AtRoute
End ltac:(lia) Msg Target Out Room Span Heap Keys Globals To Init ColdCache Placed).
- pose proof(path_mapped _ _ _ _ M AtRoute)as Mr.
destruct(ordinary_route_result_path route last packet msg (proj1 Mr) Out Msg
(system_guard_on_return route last msg ptr _ Msg Target Low End) End)
as(en & mid & frame & post & Inside & Body & EnFrame & Message & ResultAt & Post & Bind & Result).
pose proof(reached_return_time _ _ _ _ Inside)as Time;rewrite End,Body in Time;cbn[snd]in Time.
refine(process_exit_to_wrapper start mid post last ret bs arr tx msg fence first packet
(path_mapped _ _ _ _ Mr ResultAt) Post Bind Result Frame Room _).
assert(Names:forall p z,reached process_body en p z ->creation_journal_names z log).
{ intros p z R.
exact(creation_journal_reached message_wrapper s _ z log (proj1 Ms)
ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ To (reached_trans _ _ _ _ _ _ Inside R)) (proj1 Journal)). }
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ change(FLOOKUP(globals(state_frame en))(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
rewrite EnFrame;exact(Globals _ (or_introl eq_refl)). }
refine(Process Low en mid frame packet stop Count Names (Origin _ _ (reached_trans _ _ _ _ _ _ To Inside))
(reached_trans _ _ _ _ _ _ AtRoute Inside) Body ltac:(lia) Message Room Span
(allocation_heap_frame s route en packet stop Heap EnFrame) _
(registered_message_frame route en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init)
(creation_cache_frame route en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache)
(process_exit_frame start route en bs arr tx msg fence first packet EnFrame Placed)).
intros field I;change(FLOOKUP(globals(state_frame en))field=FLOOKUP(globals s)field);rewrite EnFrame;exact(Keys field I).
Qed.
End Children.
End Qz35f6.

Module Qz35f7.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd6b Qzdb Qz18f8 Qzebd Qz160f Qz161 Qz171c Qz1a85 Qzd57 Qz1614 Qzdd7 Qz1622 Qz183 Qzc30 Qz191d Qzd6c Qz1642 Qz9fd Qz6b0 Qzd66 Qz889 Qz18ad.
Open Scope N_scope.


Import Qz3295 Qz15e6 Qz696 Qze1d Qz9fa Qz186 Qz17c Qz1639 Qz191e Qzf0b Qz1a7d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzd6b Qz1cc3 Qz1eef Qz1cba Qz1f40 Qz2640 Qzd62 Qzdb Qz18f8 Qzd57 Qz2e71 Qz3295 Qz329a Qzd77 Qzf0b Qz67b Qz9fd Qz9ec Qz18ad.
Open Scope N_scope.

Import Qz329b.
Theorem fresh_storage_rows (s:S)bs pl rows count bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->(storage_before s tx fence /\forall tab,gas_cell s tx 32=Word tab ->gas_cell s tab 64=Word(n2w 1)) ->owner_journal s tx log ->
exists address,floored_rows s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx) [].
Proof.
intros Active Base LogBound (Journal & Cap) ((address & _ & (_ & Addr) & EmptyRoot & Low & _) & Next)
(History & rn & Count & Limit & Targets).
destruct Active as(hp & old & fresh & warm & Ptr & Al & Lim & Bs & Tx & Fence & Msg & Bound & BsName & Ts & Bl & Tr & Wa & Group & ND & Bounds).
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & Slot & Width & Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(leaf_table_slot s tx 32(table_address outer))in Slot.
assert(address=table_address outer)by(rewrite (proj2 Slot)in Addr;now injection Addr);subst address.

pose proof(proj1(proj1 Group outer I))as Ready.
assert(Row:truncate_row s hp outer)by exact(conj Ready(or_introl EmptyRoot)).
assert(Address:w2n log+journal_bytes<=w2n(table_address outer))by lia.
assert(Terminal:owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table [])).
{ pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
pose proof(Head 64 next (or_intror(or_introl eq_refl)))as NextSlot.
pose proof(Next _ (proj2 Slot))as E;rewrite(proj2 NextSlot)in E;injection E as ->.
eexists;exists(n2w 1).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _);refine(conj Nodes(conj NextSlot _)).
intros i v Bound0;change(0<w2n i<1)in Bound0;lia. }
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
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj Group(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _);exact Gr.
- intros p(q & Bad & _);contradiction.
Qed.

(* A runtime table group is enough here. The untouched storage table
   has next = 1, which supplies the empty registry without ordered rows. *)
Lemma untouched_payment_bag (s:S)bs pl rows n bo arr tx log buf msg fence first:
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->
(storage_before s tx fence /\forall tab,gas_cell s tx 32=Word tab ->gas_cell s tab 64=Word(n2w 1)) ->
owner_journal s tx log ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Base Key Bound Names Cold Journal (ws & item & Loc & Placed & Cache & Gap & Group).
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(runtime_subset s bs tx msg fence first _ _ Group _).
intros b len R;left;exact R. }
destruct(fresh_storage_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Runtime Base Bound Names Cold Journal)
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
End Qz35f7.

Module Qz35f8.
Import Qz464 Qz52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz1da8 Qz1e6c Qz1dac Qz1dc8 Qz4b3 Qz2a5 Qz260 Qz51.
Definition auth_start (p:prog 64):=match p with
| Dec k _ _ _=>bool_decide(k=strlit "auths")
| _=>false end.
Local Example outside_auth_start:forallb(excluded_entry auth_start sender_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example checked_auth_prefix:before_setter auth_start pure_statement (preserves_key journal_key 10) deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem prefix_journal_count {F}(en gate:state 64 F):
mapped en ->reached deleg_body en after_set_for gate ->
FLOOKUP(globals gate)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M R.
assert(Hit:auth_start after_set_for=true)by reflexivity.
pose proof(marked_delegation_lexical auth_start en gate _ outside_auth_start (proj1 M) R Hit)as Visit.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)journal_key=FLOOKUP(globals en)journal_key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y Eq E;unfold P in *;now rewrite (f_equal snd Eq:globals y=globals x). }
refine(before_setter_sound auth_start pure_statement (preserves_key journal_key 10) deleg_body en P Same _ _ _ checked_auth_prefix
en after_set_for gate (lr0 _ _) eq_refl Visit Hit).
- intros q Pure x o z Path Live E Good;pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
exact(Same x z (arithmetic_read_only_sound no_reads no_reads_sound q Pure x z o(proj1 Mx) E) Live).
- intros q f xs Off Write Here x body ls rt o z Path Live (vs & Args & Look & Tick) E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
rewrite (proj1 Mx) in Look.
exact(eq_trans(preserves_key_sound journal_key 10 f Write vs body ls rt Look (set_locals ls(dec_clock x)) z o (proj1 Mx) E) Live).
Qed.
End Qz35f8.

Module Qz35f9.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz1d8e Qz482 Qz484 Qze7a.
Import Qz31f Qz1d8f Qz6c4 Qz196 Qz34b.
Import asm.
Import panLang.
Import Qz19b Qz1da6 Qz1d8d Qz481 Qze5 Qz67a Qz67d Qz2a0.
Import extra.
Import Qz1d90 Qz1da7 Qz1853 Qz5c4.
Import Qz1c8 Qzdf8 Qz1da9 Qz18c6 Qz464.
Import Qz1dab.
Import Qz1dac Qz45f Qz9ff.
Local Opaque evaluate guest_table.
Import Qz1dc8 Qz35f8 Qz260.
Local Opaque authorizations_loop.
Theorem authorization_count_cut {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop head last te ben auths count r,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in head prefix_base written 20 24 second /\created_table head second stop 20 24 /\scan head /\written_frame s head written /\
FLOOKUP(globals head)journal_key=FLOOKUP(globals s)journal_key /\
reached deleg_body s authorizations_loop head /\evaluate(authorizations_loop,head)=(r,last) /\launch_flow r /\clock t<=clock last /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\gas_cell head te 144=Word auths /\gas_cell head te 152=Word count /\
has_word head(strlit "written")written /\has_word head(strlit "set_for")second /\
has_word head(strlit "msg")msg /\has_word head(strlit "te")te /\has_word head(strlit "benv")ben /\
has_word head(strlit "auths")auths /\has_word head(strlit "n")count /\has_word head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(fresh_authorization_pair deleg_body s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec (reached_root _ _) Run)
as(tab & second & stop & gate & outer & te & ben & H & Base & Order & St & New & Sg & Fg & Site & Tail & Frame & Tv & Bv & W & Sf & Lm & Lt & Lb).
pose proof(prefix_journal_count s gate M Site)as Key.
rewrite authorization_loop_shape in Site,Tail.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ Site Tail)as(auths & u & ReadA & At1 & R1 & F1).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(count & v & ReadN & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(i & last & I & At3 & R3 & F3).
injection I as <-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in * end.
assert(At:reached deleg_body s authorizations_loop head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(authorizations_loop,head))as[r z]eqn:E.
assert(Exit:launch_flow r /\state_frame t=state_frame z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first [reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_ <=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _ <-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow & Finish).
assert(Time:clock t<=clock z)by(pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(frame_operand_cell _ _ _ _ ReadA)as(a & La & A);change(has_word gate(strlit "te")a)in La;unfold has_word in La,Lt;rewrite Lt in La;injection La as <-.
destruct(frame_operand_cell _ _ _ _ ReadN)as(a & La & Nn);unfold has_word in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as <-.
assert(Sh:scan head)by(exact(registered_scan_same_data gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns (path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact Key|].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold has_word in *;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End Qz35f9.

Module Qz35fa.
Import Qz35f7.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd6b Qzdb Qz18f8 Qzebd Qz160f Qz161 Qz171c Qz1a85 Qzd57 Qz1614 Qzdd7 Qz1622 Qz183 Qzc30 Qz191d Qzd6c Qz1642 Qz9fd Qz6b0 Qzd66 Qz889 Qz18ad.
Open Scope N_scope.


Import Qz3295 Qz3428 Qz15e6 Qz696 Qze1d Qz9fa Qz186 Qz17c Qz1639 Qz191e Qzf0b Qz1a7d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma owner_cache_clear (s:S)bs arr tx log:
owner_journal s tx log ->cache_journal_clear s bs arr tx log.
Proof.
intros(_ & rn & Name & _ & Targets) world item Ready Placed b len Seg Up Late count i hp r N Lt Slot H R No.
pose proof(eq_trans(eq_sym Name) N)as Same;injection Same as <-.
destruct(Targets i Lt)as(tab & key & val & Cell & _ & _ & off & Member & (_ & At)).
rewrite Slot in Cell;injection Cell as <-.
exfalso;apply No;exists off;split;[cbn in Member|-*;tauto|exact At].
Qed.

Definition untouched_storage (s:S) tx fence:=
storage_before s tx fence /\forall tab,gas_cell s tx 32=Word tab ->gas_cell s tab 64=Word(n2w 1).

Theorem untouched_storage_rows (s:S)bs pl rows count bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->untouched_storage s tx fence ->owner_journal s tx log ->
exists address,floored_live s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx).
Proof.
intros Active Base LogBound Names Cold Journal.
destruct(fresh_storage_rows s bs pl rows count bo arr tx log builder msg fence first Active Base LogBound Names Cold Journal)
as(address & prior & (rn & State) & Floor).
exists address,prior;split;[exists rn,[];exact State|exact Floor].
Qed.
End Qz35fa.

Module Qz35fb.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd6b Qzdb Qz18f8 Qzebd Qz160f Qz161 Qz171c Qz1a85 Qzd57 Qz1614 Qzdd7 Qz1622 Qz183 Qzc30 Qz191d Qzd6c Qz1642 Qz9fd Qz6b0 Qzd66 Qz889 Qz18ad.
Open Scope N_scope.


Import Qz3295 Qz3428 Qz15e6 Qz696 Qze1d Qz9fa Qz186 Qz17c Qz1639 Qz191e Qzf0b Qz1a7d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz35fa Qz1852 Qzde9 Qz9f7 Qz46.
Import lemmas.

Lemma initial_untouched_storage (s:S)bs tx fence:
cold_message_rows s bs tx fence ->storage_before s tx fence ->untouched_storage s tx fence.
Proof.
intros(old & fresh & _ & Tr & Ready) Storage;split;[exact Storage|].
intros tab Slot.
destruct Storage as(addr & _ & (_ & Field) & Empty & _).
rewrite Slot in Field;injection Field as <-.
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & (_ & Cell) & _).
change(gas_cell s tx 32=Word(table_address outer))in Cell.
rewrite Slot in Cell;injection Cell as ->.
assert(I:List.In outer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ready outer I)as R.
pose proof(cold_storage_count s fence outer R Empty)as Zero.
destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & [(Lay & Head & _)|(pos & next & ((Lay & _) & _) & Range & Twice)]).
- exact(proj2(Head 64 _(or_intror(or_introl eq_refl)))).
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _).
rewrite(proj2 Zero)in Count;injection Count as <-;change(w2n next=2*0)in Twice;lia.
Qed.

Lemma untouched_at_open (s en after:S)bs tx fence packet stop h:
cold_message_rows s bs tx fence ->storage_before s tx fence ->w2n fence<=w2n packet ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->untouched_storage after tx fence.
Proof.
intros Cold Storage Below [P Q _ [Grow _] _ T D _ K] [Q' _ _ _ _ T' D' _ K'].
pose proof(eq_trans(eq_sym Q)Q')as E;injection E as <-.
assert(Keep:forall a,w2n a+8<=w2n fence ->memory after a=memory s a)
by(intros a Fit;rewrite K' by lia;apply K;lia).
split.
- exact(carried_storage_before s after tx fence Storage(eq_trans D' D)(eq_trans T' T)(fun a _=>Keep a)).
- pose proof(proj2(initial_untouched_storage s bs tx fence Cold Storage))as Next.
destruct Storage as(addr & _ & (_ & Field) & _ & Floor & Bound).
intros tab Slot;unfold gas_cell in *.
rewrite Keep in Slot by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia).
rewrite Field in Slot;injection Slot as <-.
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia).
exact(Next _ Field).
Qed.

(* The opening proof fixes the outer table. Only its root, allocation
   cursor and transaction slot must survive the preparation prefix. *)
Definition storage_header_frame (s t:S) tx:=
forall tab,gas_cell s tx 32=Word tab ->
gas_cell t tx 32=Word tab /\gas_cell t tab 56=gas_cell s tab 56 /\
gas_cell t tab 64=gas_cell s tab 64.

Lemma untouched_by_frame (s t:S)tx fence:
untouched_storage s tx fence ->storage_header_frame s t tx ->
memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
untouched_storage t tx fence.
Proof.
intros ((tab & _ & (Dom & Field) & Root & Bounds) & Next) Frame D T.
destruct(Frame tab Field)as(Link & Rt & Cursor).
split.
- exists tab;split;[exact T|split;[split;[now rewrite D|exact Link]|]].
split;[unfold root_known_empty;now rewrite Rt|exact Bounds].
- intros q Slot;rewrite Link in Slot;injection Slot as <-.
rewrite Cursor;exact(Next _ Field).
Qed.
End Qz35fb.

Module Qz35fc.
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
Import Qzd6a Qzdb Qz1edc Qz172a Qz46 Qzd57 Qzdd7 Qz260 Qz3295 Qz15f7 Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz889 Qz189c.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz353f Qzde9 Qzf0b Qz1a73 Qz1eda.

Import Qz17af Qz1a56 Qzc30 Qz183 Qzd66 Qz35fa Qz35fb Qz18ad.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_outside_message (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Group Owned H Last Grow Bs Ts D B Keep Below Key (Links & OldJournal) St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a Fit;apply Keep;[lia|now left]).
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_links_interval e site bs tx msg fence first hp top owns fence (w2n first-w2n fence)
Group H Last Grow (N.le_refl _) (or_introl Owned) Bs Ts D B _ Links).
intros a End Away;apply Keep;[exact End|lia].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
fence (w2n first-w2n fence) b len Owned Seg)as Away.
unfold contained_word in In;unfold segment_apart in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz35fc.

Module Qz35fd.
Import lemmas.
Import Qz3393 Qz35fc Qz353f Qz35fa Qzdd7 Qz260 Qzd57.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz6c3 Qzdb Qz3 Qz2f5 Qz4ab Qze89 Qz1 Qz4b5 Qzdcc Qz12c7 Qzd68 Qz352 Qz46 Qze5 Qzdf8 Qz1757 Qzd8a Qz18b4 Qz45b Qz17 Qz2a3 Qz38f Qz9e0 Qz1e22 Qz18bf Qz18c6 Qz2ff Qz2e4 Qze7a Qze01 Qzd8e Qz31f Qz7e Qz9ff Qz461 Qz51 Qz18b7 Qz175c Qz18be Qz4b9 Qz1a3 Qzf0b Qz5 Qz1d Qz9df Qz162 Qz1c8 Qz1e20.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2c75 Qz338a Qz3392 Qz3391 Qz329b Qz3385 Qz3388 Qz4b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.
Definition depth_journal (s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s /\
fee_links tx log s /\untouched_storage s tx fence.

Lemma depth_journal_frame (s t:S):
frame_record ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep (D0 & Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & Fm & Msg & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site x ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:preserves_phrase depth_prepare en depth_journal depth_prepare).
{ refine(depth_prepare_from_two_calls_hi en ev msg depth_journal M A R C (proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own) _).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(entry_reached depth_prepare en site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia) _).
exact(depth_journal_frame x (set_locals ls(dec_clock x)) R Own (path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl (fun _ _ _=>eq_refl) Dx). }
apply(Plan en r z (reached_root _ _) Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.
End Qz35fd.

Module Qz35fe.
Import Qzd57.
Import Qz339a Qz35fd Qz35fc Qzdd7 Qz260.
Import Qz1e30 Qz1e2f.
Import Qz18c4 Qz1b0c Qzd68 Qz18bb Qza4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf2e Qzdf8 Qz46 Qzd8a Qz50 Qz1a3 Qz4b Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz18bf Qz18b7 Qz175c Qz18b4 Qzf0b Qz18be Qz1599 Qz67b Qz4c6 Qz4c8 Qz4c5 Qz18c2 Qz12c7 Qz945 Qz17bd Qz1853 Qz13e7 Qz390 Qz2a5 Qz162 Qzc2d Qzc30 Qz5e7 Qz5e8.
Import Qz5e6 Qz18c3.
Import Qz464 Qz2029 Qz3 Qz1a6e Qz6c6 Qz4c9 Qz2b8 Qzd8a Qz45f Qz17 Qz18c0 Qz2ff Qz7e Qz51 Qz466 Qz5 Qz93 Qz1a2.

Import extra.
Local Opaque evaluate guest_table.
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qz93.global_env F (arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check (arithmetic_reader 12) b=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import Qz3393 Qz3392 Qz338a Qz18ca Qz329b Qz3385 Qz9ff.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(dispatch_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall gate,reached dispatch_body en dispatch_alloc gate ->P gate ->dispatch_warm_header gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->calls_here site f args ->
reached dispatch_body en site x ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k (strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
gas_cell t ev 112=gas_cell s ev 112 ->Live R t).
{ intros R Reg s t Ms (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St) hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R (proj1 Gr) Reg Ptr Top (proj1 Span)
_ _ Dom Byte _ LogBefore Count Fee St);try (apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h & _ & _ & _ & Ptr0 & _ & _ & _ & _ & Lo & Fit & End & _).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite frame_slot_offset in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(registered_scan_message_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span (fun k I=>Keys k(or_intror I)) Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK (Keys _ (or_introl eq_refl)) _ Dom Byte Keep Cold Cache).
intros k [-> | ->];apply Keys;cbn;tauto.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp top i ev R (proj1 Gr) Reg
Ptr Top (proj1 Span) Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall (R:word 64->N->Prop) initial root extra mark,
R fence(w2n first-w2n fence) ->
reached dispatch_body en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->preserves_phrase root initial (Live R) q) ->
site_invariant_check (fun q=>extra q ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&mark q f)root=true ->
preserves_phrase root initial (Live R) root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(mapped_site_invariant_check root initial (Live R) _ _ root (path_mapped _ _ _ _ M Origin) Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound q Pure s t o (proj1 Ms)Run) Dom Byte Prior).
+ pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:active_child s ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_message_offset _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(dispatch_message_store_argument en s ev msg _ (proj1 M) Active Slot Link At Msg)as Named.
destruct(Qz18c2.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as[w ->].
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al (conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a _;exact(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))a).
-- unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite frame_slot_offset in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_frame_offset _ _ Frame)as(i & Inside & ->).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr _ Al (conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(store_above s t _ _ (ev+n2w i)%w scratchStart Ms (gas_address_eval s _ ev i SiteEv)
ltac:(rewrite frame_slot_offset by(destruct Cells;lia);pose proof(proj1 Rec);lia) Run a ltac:(lia)).
-- destruct(Qz18c2.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Frame v V)as(w & ->).
unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (gas_address_eval s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite frame_slot_offset in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:active_child x ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx (arithmetic_reader_sound 8 f Reader vs body ls rt Lookup (set_locals ls(dec_clock x)) y o (proj1 Mx) Run) Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(quiet_call_finishes_as_return x y _ args body ls rt o (proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(alloc_call_frame x y args body ls rt ret (proj1 Mx) Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h (heap_next h nb) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hp Top (aligned_heap_next h nb)
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate)) _ D B (fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m (ev+n2w 112)%w)Mem)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(dispatch_writer_classes f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx) Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq) Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(run_memory_cell body(set_locals ls(dec_clock x))a (proj1 Mx)
(below_frame_fee_footprint x _ _ _ _ _ ev a (proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
* exact(run_memory_cell body(set_locals ls(dec_clock x))(ev+n2w 112)%w (proj1 Mx)
(separated_fee_writes x _ _ _ _ _ ev _ (proj1 Mx)Cur (message_outside_fee_words ev Rec) Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
+ pose proof(entry_reached dispatch_body en site x f args body ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y (Phase site f x Visit0 Mark) Data NoCopy Here At Enter Run Good ltac:(lia) Cur
(Same x (set_locals ls(dec_clock x)) Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:preserves_phrase dispatch_body en P dispatch_alloc).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(dispatch_allocated_copy s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h (heap_next h(n2w 24)) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top (aligned_heap_next _ _) ltac:(lia) (G journal_key ltac:(discriminate)) _ Dom Byte (fun a Bound _=>Words a (or_introl Bound)) _).
2:{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(mapped_preserved _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml (f_equal (@memory_globals _) End) (f_equal (@memaddrs _ _) End) (f_equal (@be _ _) End)).
set(top:=heap_next h(n2w 24))in *.
set(R:=add_interval owns h top).
assert(Expanded:runtime_tables_owning mid bs tx msg fence first R).
{ refine(reserved_tables_across_fresh_region s mid bs tx msg fence first h top owns _ _ (proj1(proj1(proj1(proj1 Prior)))) Ptr Top (aligned_heap_next _ _) ltac:(lia)
(G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) Dom Byte (fun a Bound=>Words a(or_introl Bound))).
intros b len [Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_ & Cat) & Sep) & Rest) & Extra);exact(conj(conj(conj(conj Expanded Cat) Sep)Rest)Extra). }
assert(Copied:copied_warm_header mid ev msg).
{ exact(allocated_warm_header s mid ev msg bs tx fence first h owns (proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached dispatch_copy_rest mid site x ->dispatch_buffer_site site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid dispatch_copy_rest (fun _=>false) dispatch_buffer_site (or_introl Region) To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans) mid o last (reached_root _ _) Stage Tail Good)
as((((Rt & Cat) & Sep) & Rest) & Extra).
exact(conj(conj(conj(conj(runtime_table_restriction last bs tx msg fence first R owns (fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:preserves_phrase dispatch_body en P dispatch_body).
{ refine(Check owns en dispatch_body copy_leaf dispatch_outer_site Region (reached_root _ _) _ _ (proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z (reached_root _ _) Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.
End Qz35fe.

Module Qz35ff.
Import Qz35fd Qz35fc Qzdd7 Qz260 Qzd57.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz45b Qz5f Qz2ac Qz4ff Qz6cf Qz484 Qz482 Qz481 Qz63 Qz7e Qz17 Qz466 Qzf0b Qz18be Qz1599 Qz67b Qz18b7 Qz175c Qz18b4 Qz4b Qz162 Qzc2d Qzc30 Qz46 Qz1 Qz2b7 Qz2ff Qz22 Qz5 Qz3 Qz6cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3393 Qz3392 Qz338a Qz6de Qz4c6 Qz1a3 Qz31f Qz7f Qze5 Qzdb Qzde9 Qzdf8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal (en x z:S) site args body ls rt r:
mapped en ->dispatch_order en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached dispatch_body en site x ->calls_here site(strlit "compute_jumpdests")args ->
Qz7e.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look call z ex (proj1 Mx) Eval). }
destruct(bitmap_call_length x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 Mx) N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns (proj1 Gr) Region Ptr Top
(N.le_refl _) _ _ D B _ LogBefore _ Fee St);try (rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(registered_scan_handler_field call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) _ D B W).
intros k [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k [-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(transfer_fields_message_write call z bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold gas_cell;apply Keep;right;lia.
Qed.
End Dispatch.
End Qz35ff.
