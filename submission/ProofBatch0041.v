From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0022 ProofBatch0002 ProofBatch0012 ProofBatch0023 ProofBatch0024 ProofBatch0025 ProofBatch0001 ProofBatch0006 ProofBatch0031 ProofBatch0011 ProofBatch0030 ProofBatch0035 ProofBatch0010 ProofBatch0034 ProofBatch0013 ProofBatch0036 ProofBatch0029 ProofBatch0021 ProofBatch0040 ProofBatch0014 ProofBatch0003 ProofBatch0005 ProofBatch0009 ProofBatch0039 ProofBatch0038 ProofBatch0028 ProofBatch0037 ProofBatch0027 ProofBatch0032 ProofBatch0020 ProofBatch0016 ProofBatch0019 ProofBatch0033 ProofBatch0008 ProofBatch0015 ProofBatch0026 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From InitE.Baseline Require Submission.
From Stdlib Require List FunctionalExtensionality.

Module Qz700.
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
Import Qz4c4 Qz7 Qz494.
Import Qz6ff Qz190 Qz1c5 Qz4d Qz8c.
Definition free_result_slot {F}(s:state 64 F) ev:=stack_in_bounds s ev /\cell_nat s ev 16<1024.
Theorem returned_pop_frees_slot {F}(s t:state 64 F) ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
cell_nat t ev 16+1=cell_nat s ev 16 /\free_result_slot t ev.
Proof.
intros Ev (Size & Cap) Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & last & Read & Rest & End).
change(eval s(gas_load(strlit "ev")16)=Some v) in Read;destruct(scalar_load_word _ _ _ Read) as(sp & ->).
destruct(after_raise_guard _ _ _ _ _ _ _ Rest) as(Test & _).
assert(Pos:sp<>n2w 0).
{ intro Z;rewrite Z in Test;cbn [eval set_var set_locals locals] in Test;rewrite FLOOKUP_UPDATE in Test;discriminate Test. }
pose proof(read_cell_word _ _ _ _ (gas_address_eval s _ ev 16 Ev) Read) as Cell.
destruct(stack_pop_frame s t ev sp ret Ev Read Run) as(_ & New & Other).
assert(Unchanged:cell_nat t ev 232=cell_nat s ev 232).
{ unfold cell_nat,gas_cell;rewrite Other;[reflexivity|intro Eq;apply(proj1(Qz68.offset_equal ev 232 16 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate Eq]. }
assert(S:cell_nat s ev 16=w2n sp) by(unfold cell_nat,gas_cell;rewrite Cell;reflexivity).
assert(Positive:0<w2n sp) by(destruct(N.eq_dec (w2n sp) 0) as[Z|NZ];[exfalso;apply Pos;rewrite <-(n2w_w2n sp),Z;reflexivity|lia]).
assert(H:cell_nat t ev 16=w2n sp-1).
{ unfold cell_nat;rewrite New;change(w2n(sp-n2w 1)%w=w2n sp-1);rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);reflexivity. }
unfold free_result_slot,stack_in_bounds;lia.
Qed.
End Qz700.

Module Qz701.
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
Import Qz4c4 Qz7 Qz494.
Import Qz6ff Qz1c5 Qz4d Qz8c.
Import Qz700 Qz67 Qz175 Qz480.
Import Qz1a8 Qz185 Qz17d Qz9d Qz190.
Definition operand_binding_price (f:mlstring):option N:=
if bool_decide(f=strlit "stack_pop") then Some 1 else
if bool_decide(f=strlit "to_address_masked") then Some 0 else None.
Lemma operand_binding_height {F}(s t:state 64 F) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
stack_in_bounds s ev ->binding_reaches s t key f args ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\stack_in_bounds t ev /\cell_nat t ev 16+cost=cell_nat s ev 16 /\cell_nat t ev 232=cell_nat s ev 232.
Proof.
intros Check M Fm Ev Bounds (vs & b & ls & sh & rv & z & Args & Look & Run & ->).
assert(Room:w2n ev+280<=dimword 64) by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
unfold operand_binding_price in Check;destruct(bool_decide(f=strlit "stack_pop")) eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as <-.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
set(en:=set_locals ls(dec_clock s)) in *.
destruct(returned_pop_frees_slot en z ev rv Ev Bounds Run) as(H & Valid & _).
destruct(gas_cell en ev 16) as[sp] eqn:S.
assert(R:eval en(frame_slot 16)=Some(ValWord sp)) by(apply(frame_slot_read en ev 16 sp Ev);[apply(scalar_frame_access en ev 16 M Fm);lia|exact S]).
destruct(stack_pop_frame en z ev sp rv Ev R Run) as(G & _ & Other).
assert(Cap:cell_nat z ev 232=cell_nat en ev 232).
{ unfold cell_nat,gas_cell;rewrite Other;[reflexivity|intro Eq;apply(proj1(Qz68.offset_equal ev 232 16 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate Eq]. }
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|exact(conj Valid (conj H Cap))].
- destruct(bool_decide(f=strlit "to_address_masked")) eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as <-|discriminate Check].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev rv (proj1 M) Ev ltac:(lia) Run) as(G & Mem).
assert(Same:forall off,off=16 \/off=232 ->cell_nat z ev off=cell_nat s ev off).
{ intros off D;unfold cell_nat,gas_cell;rewrite Mem;[reflexivity|left;destruct D as[->| ->];rewrite frame_address by lia;lia]. }
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
change(stack_in_bounds z ev /\cell_nat z ev 16+0=cell_nat s ev 16 /\cell_nat z ev 232=cell_nat s ev 232).
unfold stack_in_bounds in *;rewrite !Same by auto;lia.
Qed.
End Qz701.

Module Qz702.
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
Import Qz4c4 Qz7 Qz494.
Import Qz6ff Qz190 Qz1c5 Qz4d Qz8c.
Import Qz700 Qz67 Qz175 Qz480.
Import Qz701 Qz185.
Fixpoint scan_message_operands (fuel:nat)(p:prog 64):prog 64*N:=
match fuel,p with
|S k,DecCall _ _ f _ rest=>match operand_binding_price f with
|Some cost=>let '(tail,n):=scan_message_operands k rest in (tail,cost+n)
|None=>(p,0) end
|_,_=>(p,0) end.
Theorem scan_message_operands_sound {F} fuel p root(start s t:state 64 F) ev ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\stack_in_bounds u ev /\cell_nat u ev 16+n=cell_nat s ev 16 /\cell_nat u ev 232=cell_nat s ev 232.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Stack Site E.
Ltac unchanged_scan S st last:=injection S as <- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;lia]]]]].
- unchanged_scan Scan s t.
- destruct p;try solve[unchanged_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name) in *;set(rest:=q) in * end.
cbn [scan_message_operands] in Scan;destruct(operand_binding_price f) as[cost|] eqn:Price;[|unchanged_scan Scan s t].
destruct(scan_message_operands k rest) as[q consumed] eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & b & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call) as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u) in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es) by(exists vs,b,ls,rt,val,z;auto) end.
destruct(operand_binding_height s mid _ f _ ev cost Price M Fm Ev Stack Bind) as(Em & Valid & H & Cap).
assert(Mid:mapped mid) by exact(mapped_preserved _ _ _ _ Call M).
destruct(IH rest mid last q consumed Next Mid Fm Em Valid At Body) as(u & finish & Path & R & Mem & Eu & Vu & Count & Same).
exists u,finish;split;[exact Path|split;[exact R|split;[rewrite End;exact Mem|split;[exact Eu|split;[exact Vu|split;lia]]]]].
Qed.
Definition message_operands op:=scan_message_operands 8 (function_body(opcode_decl op)).
End Qz702.

Module Qz703.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qzde Qz50.
Local Opaque guestAst guest_table evaluate.
Definition saved_cells (ev rec:word64)(a:word64):Prop:=
a=(rec+n2w 48)%w \/a=(rec+n2w 56)%w \/a=(ev+n2w 208)%w \/a=(ev+n2w 224)%w.
Lemma saved_outside_handler ev rec a: w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
saved_cells ev rec a ->handler_outside ev rec a.
Proof.
intros Sep Room Cells;split.
- intros j J Eq;assert(B:j<=192 /\ j<>208 /\ j<>224) by(destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct Cells as [->|[->|[->| ->]]];apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- intro Eq;destruct Cells as [->|[->|[->| ->]]];apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz703.

Module Qz704.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qzde Qz50.
Local Opaque guestAst guest_table evaluate.
Import Qz466 Qz469 Qz703.

Definition record_band (ev rec p:word 64):=p=rec \/(w2n ev+280<=w2n p /\w2n p+104<=dimword 64).
Definition record_chain_band ev rec root (stack:list(word 64)):=record_band ev rec root /\forall p,List.In p stack ->record_band ev rec p.
Lemma band_slot_outside ev rec p off:w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->
record_band ev rec p ->off<104 ->off<>32 ->handler_outside ev rec (p+n2w off)%w.
Proof.
intros Gap Room Band Bound NotDone;destruct Band as [->|(Old & Fit)];split.
all:try (intros i In;assert(I:i<=192) by(destruct In as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia)).
all:intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz704.

Module Qz705.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz325 Qzd4 Qz8c Qz18 Qzde Qzf2 Qz461 Qz466 Qz3b9 Qz3d2 Qz3d1 Qz486 Qz2b4 Qz489 Qzd3.
Open Scope N_scope.

Definition saved_address root stack (a:word 64):=
a=(root+n2w 16)%w \/exists rec off,List.In rec stack /\List.In off [8;16;48;56] /\a=(rec+n2w off)%w.



Import Qz704 Qz2ec.
End Qz705.

Module Qz706.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qzd4 Qzd2 Qz1d0 Qz8f Qzd3 Qz7 Qza1 Qz51 Qz50 Qz18 Qz12f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Lemma empty_union_memory {F}(s t:state 64 F) src rv:
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word(n2w 0) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run;
assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply return_zero_state in Run;subst last;reflexivity.
Qed.
End Qz706.

Module Qz707.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qzd3 Qz325 Qz2c8 Qz55 Qz54 Qz17c Qz3e4 Qz6e9 Qz60c Qz479 Qz473 Qz491 Qz48f Qz48e.
Open Scope N_scope.
Definition repayment_call f:=bool_decide(f=strlit "htab_union_into" \/ f=strlit "log_append").
Definition repayment_leaf(p:prog 64):=match p with
|Store a e=>slot_write [96] a e|_=>read_only(fun _=>false)p end.
Example repayment_syntax:invariant_check repayment_leaf repayment_call after_repayment=true /\
keeps_key(strlit "ev")leaves_active after_repayment=true /\
evm_safe_callee 18(strlit "htab_union_into")=true /\evm_safe_callee 18(strlit "log_append")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz707.

Module Qz708.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz170 Qz74 Qz50 Qz4a Qz51 Qz3 Qz1 Qz18.
Open Scope N_scope.

(** Only the start of a store needs checking. Each additional word of a
    successful aggregate store stays above that start in ordinary memory. *)
Fixpoint stores_at_offsets (key:mlstring) (limit:N) (p:prog 64) : bool :=
match p with
| Seq (Store addr _) tail =>
match fixed_offset key addr with
| Some off => (off <=? limit) && stores_at_offsets key limit tail
| None => false end
| panLang.Return _ => true
| _ => false end.

Theorem stores_at_offsets_preserve_below {F} key limit p :
stores_at_offsets key limit p=true -> forall (s t:state 64 F) base r,
mapped s -> has_word s key base -> w2n base+limit<dimword 64 ->
evaluate(p,s)=(r,t) -> forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
induction p;intros Q st t base r M K Room E a Low;try discriminate Q.
- destruct p1;try discriminate Q;cbn [stores_at_offsets] in Q.
destruct (fixed_offset key e) as [off|] eqn:Addr;[|discriminate Q].
apply andb_true_iff in Q as (Le & Tail);apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(Store e e0,st)) as [res u] eqn:Store.
assert(Frame:locals u=locals st /\ memory u a=memory st a).
{ rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store.
rewrite(fixed_address _ _ _ _ _ Addr K) in Store.
destruct(eval st e0);[|injection Store as <- <-;auto].
cbn [ValWord] in Store;rewrite(proj2 M) in Store;destruct(mem_stores _ _ _ _) as [m|] eqn:W;
[|injection Store as <- <-;auto].
injection Store as <- <-;split;[reflexivity|].
assert(B:w2n base<=w2n(base+n2w off)%w) by (rewrite frame_slot_offset by lia;lia).
exact(stores_above _ _ _ _ _ B W a Low).
}
destruct Frame as (Loc & Mem);destruct res;[injection E as <- <-;exact Mem|].
rewrite (IHp2 Tail u t base r (mapped_preserved _ _ _ _ Store M) ltac:(unfold has_word;rewrite Loc;exact K) Room E a Low);exact Mem.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Definition point_initialiser p:=p=function_body guestFn_ec_set_infinity \/ p=function_body guestFn_ec_set_affine.
Corollary point_initialiser_frame {F} p (s t:state 64 F) pt r:
point_initialiser p -> mapped s -> has_word s(strlit "pt")pt ->w2n pt+96<=dimword 64 ->
evaluate(p,s)=(r,t) ->forall a,w2n a<w2n pt ->memory t a=memory s a.
Proof.
intros Init M P Room;apply(stores_at_offsets_preserve_below (strlit "pt") 64 p);try assumption;[destruct Init as [->| ->];reflexivity|lia].
Qed.
End Qz708.

Module Qz709.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition account_initializers:=match function_body guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Example account_initializers_shape:function_body guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]account_initializers /\
stores_at_offsets(strlit "a")48 account_initializers=true.
Proof. split;reflexivity. Qed.
Theorem new_account_preserves_older {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_acct_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Fit Run;rewrite(proj1 account_initializers_shape) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite(proj1 Map),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 56) tmp (proj1 Map) eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Mb:mapped b) by exact(mapped_preserved _ _ _ _ Allocate Map).
intros a Low;change(memory last a=memory s a).
rewrite(stores_at_offsets_preserve_below _ _ _ (proj2 account_initializers_shape) b last hp _ Mb ltac:(apply bind_same)
ltac:(change(w2n hp<=2952790016) in Fit;change(w2n hp+48<18446744073709551616);lia) Next a Low).
exact(f_equal(fun m=>m a)Mem).
Qed.
Theorem empty_account_preserves_older {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_acct_empty,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Fit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & last & Args & Look & Construct & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "acct_new")=Some([(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)],(function_body guestFn_acct_new,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn Look) as ->.
pose proof(new_account_preserves_older (set_locals ls(dec_clock s)) z hp val Map Hp Fit Construct) as Keep.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;destruct(eval _ _) in Tail;[|discriminate Tail];destruct(_<=?_) in Tail;[injection Tail as _ <-|discriminate Tail];exact Keep.
Qed.
End Qz709.

Module Qz70a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz334 Qz3ab.
Import Qze6 Qz548 Qz541 Qz17f Qz14a Qz546 Qz14b Qz50 Qz68 Qz42 Qz81.
Definition get_comparison:=match find_binding(strlit "eq")(function_body guestFn_htab_get) with Some p=>p|_=>panLang.Skip end.
Lemma hit_pair_return {F}(s t:state 64 F) e ret:
evaluate(panLang.Return(panLang.RStruct[Const(n2w 1);e]),s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct[ValWord(n2w 1);v].
Proof.
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];destruct(eval s e) as[v|];[|discriminate];cbn;intros E;destruct(_<=?_) in E;[injection E as <- _;eauto|discriminate E].
Qed.
Theorem resident_get_comparison {F}(s t:state 64 F) stored key ret:
mapped s ->has_word s(strlit "key")key ->has_word s(strlit "klen")(n2w 20) ->
eval s existing_key_address=Some(ValWord stored) ->~different_keys s stored key 20 ->
evaluate(get_comparison,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[ValWord(n2w 1);v].
Proof.
intros Map Key Len Addr Same Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Compare & Tail & ->).
change(extra.OPT_MMAP(eval s)[existing_key_address;loc "key";loc "klen"]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "key")=Some(ValWord key)) in Key;change(eval s(loc "klen")=Some(ValWord(n2w 20))) in Len.
rewrite Addr,Key,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Compare with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(NZ:result<>ValWord(n2w 0)).
{ intro E;subst result;apply Same;exact(rejected_access_key en z stored key 20 Map eq_refl eq_refl eq_refl (or_introl eq_refl) Compare). }
rewrite(evaluate_eqn(Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail.
cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail;destruct(decide(strlit "eq"=strlit "eq")) in Tail;[|contradiction].
destruct result as[[val]| |];cbn [ValWord asm.word_cmp] in Tail;try discriminate Tail.
destruct(bool_decide(val=n2w 0)) eqn:Z in Tail;[exfalso;apply NZ;apply bool_decide_spec in Z;subst val;reflexivity|].

rewrite(evaluate_eqn panLang.Skip) in Tail;cbn [evaluate_body] in Tail.
exact(hit_pair_return _ _ _ _ Tail).
Qed.
End Qz70a.

Module Qz70b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz334 Qz3ab.
Import Qz548 Qz541 Qz17f Qz14a Qz546 Qz14b Qz50 Qz68 Qz42 Qz81.
Import Qz54 Qz70a Qz591 Qz56f Qz151 Qz184 Qz166 Qz152 Qz4d Qz18a Qz544.
Definition sender_leaf_key (keys stride leaf:word 64):=(keys+(leaf*stride+n2w 0))%w.
Definition resident_sender_index {F}(s:state 64 F) tab key (accept:word 64->word 64->Prop):=exists keys stride nodes root live tag,
leaf_table_slot s tab 0(n2w 20) /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 56 root /\
ordered_nodes s nodes(n2w 160)live tag /\live root /\
forall leaf,live leaf ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=n2w 160)root leaf ->
leaf<>n2w 0 /\~different_keys s (sender_leaf_key keys stride leaf)key 20 /\accept nodes leaf.
Definition resident_sender_table {F}(s:state 64 F) tab key:=resident_sender_index s tab key(fun _ _=>True).
Theorem resident_sender_lookup {F}(s t:state 64 F) tab key ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->resident_sender_table s tab key ->
evaluate(function_body guestFn_htab_get,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[ValWord(n2w 1);v].
Proof.
intros Map T Key (keys & stride & nodes & root & live & tag & Len & Str & Keys & Ns & Root & Ordered & Top & Member) Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & A & L & Find & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T,Key in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Find with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(lookup_routed_result en z tab(n2w 20) nodes root live tag key result eq_refl eq_refl Len Ns Root Ordered Top Find) as(leaf & -> & Live & Walk).
destruct(Member leaf Live Walk) as(NZ & Same & _).
pose proof(leaf_preserves_frame en z _ (proj1 Map) Find) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Leaf:has_word b(strlit "leaf")leaf) by apply bind_same.
assert(G:eval b zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite Leaf;cbn [ValWord asm.word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
rewrite(evaluate_eqn(Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail;
lazymatch type of Tail with context[evaluate(If ?cond ?yes ?no,b)]=>rewrite(if_zero cond yes no b G) in Tail end;
rewrite(evaluate_eqn panLang.Skip) in Tail;cbn [evaluate_body] in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(len & v & Read & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(str & v1 & ReadS & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as(ks & v2 & ReadK & End & ->).
assert(Tb:has_word b(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Lb:leaf_table_slot b tab 0(n2w 20)) by(change(leaf_table_slot(state_frame z)tab 0(n2w 20));rewrite Frame;exact Len).
change(eval b(table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ Tb (proj1 Lb)(proj2 Lb)) in Read;injection Read as <-.
lazymatch type of ReadS with eval ?st _=_=>set(b1:=st) in * end.
assert(T1:has_word b1(strlit "t")tab) by(apply bind_other;[discriminate|exact Tb]).
assert(Sb:leaf_table_slot b1 tab 8 stride) by(change(leaf_table_slot(state_frame z)tab 8 stride);rewrite Frame;exact Str).
change(eval b1(table_arg 8)=Some str) in ReadS;rewrite(header_read_at _ _ _ _ T1 (proj1 Sb)(proj2 Sb)) in ReadS;injection ReadS as <-.
lazymatch type of ReadK with eval ?st _=_=>set(b2:=st) in * end.
assert(T2:has_word b2(strlit "t")tab) by(apply bind_other;[discriminate|exact T1]).
assert(Kb:leaf_table_slot b2 tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Keys).
change(eval b2(table_arg 32)=Some ks) in ReadK;rewrite(header_read_at _ _ _ _ T2 (proj1 Kb)(proj2 Kb)) in ReadK;injection ReadK as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(ready:=st) in * end.
apply(resident_get_comparison ready v2 (sender_leaf_key keys stride leaf) key ret).
- exact(mapped_preserved _ en _ _ Find Map).
- unfold ready,b2,b1,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key.
- unfold ready,b2,b1,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold existing_key_address,ready,b2,b1,b;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros Diff;apply Same;apply(different_keys_frame s ready _ _ _ Frame Diff).
- exact End.
Qed.
End Qz70b.

Module Qz70c.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f.
Import Qz53d Qz18a Qz151.

Import Qz540.
Import Qz18b Qz181 Qz17f Qz182 Qz34 Qz14b Qz25 Qz54 Qz42.
Import Qz584 Qz583 Qz18c.
Import Qz527 Qz589.
Import Qz58b Qz548 Qz546 Qz541.
Theorem resident_set_updates_leaf {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->
~different_keys s a b size ->evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
exists fuel w fin, evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M B A Len Width Equal E;rewrite set_comparison_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
unfold after_set_comparison in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body same_key_guard eval] in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail;destruct(bool_decide(w=n2w 0)) eqn:Same.
- apply bool_decide_spec in Same;subst w;exfalso;apply Equal;exact(rejected_access_key entry z a b size M eq_refl eq_refl eq_refl Width Call).
- cbn [negb] in Tail;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
exists(clock cont),w,fin;auto.
Qed.
End Qz70c.

Module Qz70d.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz546 Qz70b Qz70c Qz584.
Import Qz1c.
Lemma resident_update_globals {F}(s t:state 64 F) ret:evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & Put & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
exact(proj2(store_keeps_bindings _ _ _ _ Put)).
Qed.
Import Qz677 Qz583.
Theorem resident_sender_set_exact {F}(s t:state 64 F) tab key value ret accept:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->eval s(Var Local(strlit "value"))=Some(Val value) ->
resident_sender_index s tab key accept ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\exists nodes leaf,accept nodes leaf /\memory t(node_field_word nodes leaf(n2w 8))=value /\forall a,a<>node_field_word nodes leaf(n2w 8) ->memory t a=memory s a.
Proof.
intros M T K V (keys & stride & nodes & root & live & tag & Len & Str & Ks & Ns & Root & Tree & Top & Member) Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(table_arg 8)=Some str) in ReadS.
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
destruct(lookup_routed_result entry z tab(n2w 20)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(Member leaf Valid Path) as(NZ & Same & Protected).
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
assert(Adr:eval st0 existing_key_address=Some(ValWord(sender_leaf_key keys stride leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(K0:has_word st0(strlit "key")key) by(unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Len0:has_word st0(strlit "klen")(n2w 20)) by(unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(resident_set_updates_leaf st0 last (sender_leaf_key keys stride leaf) key 20 ret (mapped_preserved _ entry _ _ Call M) K0 Adr Len0 (or_introl eq_refl)
ltac:(intro Diff;apply Same;exact(different_keys_frame s st0 _ _ _ F0 Diff)) End) as(fuel & w & fin & Update & Fr).
lazymatch type of Update with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(unfold pre,st0,lookup_end,before,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Np:leaf_table_slot pre tab 40 nodes) by(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns).
assert(Lp:has_word pre(strlit "leaf")leaf) by(change(has_word(set_var(strlit "eq")(ValWord w)st0)(strlit "leaf")leaf);apply bind_other;[discriminate|exact L]).
assert(Vp:eval pre(Var Local(strlit "value"))=Some(Val value)) by(unfold pre,st0,lookup_end,before;cbn [eval set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(return_after_store _ _ _ _ _ _ Update)as(written & Put & Exit).
assert(Addr:eval pre existing_value_address=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ unfold existing_value_address;cbn[eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ Tp(proj1 Np)(proj2 Np)),Lp;reflexivity. }
destruct(stored_scalar _ _ _ _ _ _ Addr Vp Put)as(_ & Lane & Unchanged).
pose proof(resident_update_globals pre fin ret Update)as GG.
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;[injection Exit as _ <-|discriminate Exit].
split;[change(globals(state_frame last)=globals(state_frame s));rewrite Fr;exact(eq_trans GG(f_equal (@globals 64 F) F0))|].
exists nodes,leaf;split;[exact Protected|split;[change(memory(state_frame last)(node_field_word nodes leaf(n2w 8))=value);rewrite Fr;exact Lane|intros x Sep]];change(memory(state_frame last)x=memory(state_frame s)x);rewrite Fr.
exact(eq_trans(Unchanged x Sep)(f_equal(fun st=>memory st x) F0)).
Qed.

Theorem resident_sender_set_idempotent {F}(s t:state 64 F) tab key value ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
resident_sender_index s tab key (fun nodes leaf=>memory s(node_field_word nodes leaf(n2w 8))=value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ forall a,memory t a=memory s a.
Proof.
intros M T K V Index Run.
destruct(resident_sender_set_exact s t tab key value ret _ M T K V Index Run)
as(G & nodes & leaf & Old & New & Other).
split;[exact G|intro a;destruct(classical_dec(a=node_field_word nodes leaf(n2w 8)))as[->|Apart];[exact(eq_trans New(eq_sym Old))|exact(Other a Apart)]].
Qed.
End Qz70d.

Module Qz70e.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz546 Qz70b Qz70c Qz584.
Import Qz1c.
Import Qz70d.


Theorem resident_sender_set {F}(s t:state 64 F) tab key value ret accept:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->eval s(Var Local(strlit "value"))=Some(Val value) ->
resident_sender_index s tab key accept ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\exists nodes leaf,accept nodes leaf /\forall a,a<>node_field_word nodes leaf(n2w 8) ->memory t a=memory s a.
Proof.
intros M T K V Index Run.
destruct(resident_sender_set_exact s t tab key value ret accept M T K V Index Run)
as(G & nodes & leaf & Member & _ & Keep).
split;[exact G|exists nodes,leaf;exact(conj Member Keep)].
Qed.
End Qz70e.

Module Qz70f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1 Qz54 Qz18 Qz653 Qz655 Qz378 Qz706 Qz70b Qz70e Qz14e Qz1c7 Qz67 Qz31e.
Open Scope N_scope.
Local Abbreviation union :=(function_body guestFn_htab_union_into).
Local Abbreviation setter :=(function_body guestFn_htab_set).

Definition framed_union_setters {F}(s:state 64 F) dst (P:footprint):=forall u key val,
reached union s setter u ->has_word u(strlit "t")dst ->has_word u(strlit "key")key ->has_word u(strlit "value")val ->
resident_sender_index u dst key (fun nodes leaf=>forall a,P a ->a<>node_field_word nodes leaf(n2w 8)) \/
forall z rv,evaluate(setter,u)=(Some(panSem.Return rv),z) ->
exists W,disjoint_cells P W /\writes_within W (memory u)(memory z).

Theorem union_setters_frame {F}(s t:state 64 F) dst rv (P:footprint):
mapped s ->has_word s(strlit "dst")dst ->framed_union_setters s dst P ->
evaluate(union,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M D Setters Run a A.
set(J:=fun st:state 64 F=>holds(word_points_to a (memory s a))(memory st)).
refine(union_iteration_return s J (proj1 M) _ t rv Run eq_refl).
intros u z value Hit Body Before.
destruct(union_setter_arguments s u dst (proj1 M) D Hit)as(caller & key & val & _ & T & K & V & _).
assert(Mu:mapped u)by(split;[exact(path_code _ _ (proj1 M) _ _ Hit)|rewrite(reached_domain _ _ _ _ Hit);exact(proj2 M)]).
destruct(Setters u key val Hit T K V)as[Resident|Other].
- destruct(resident_sender_set u z dst key (panSem.Word val) value _ Mu T K V Resident Body)as(_ & nodes & leaf & Sep & Frame).
change(memory z a=memory s a);rewrite Frame by exact(Sep a A);exact Before.
- destruct(Other z value Body)as(W & Sep & Write).
apply(heap_frame (word_points_to a (memory s a)) W (memory u)(memory z) Write);[|exact Before].
intros x Eq;change(x=a)in Eq;subst;apply Sep,A.
Qed.
End Qz70f.

Module Qz710.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem spare_list_slot {F}(s t:state 64 F) l data n cap esz rv:
has_word s(strlit "l")l ->has_word s(strlit "esz")esz ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word n ->gas_cell s l 16=panSem.Word cap ->
w2n n<w2n cap ->evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(data+n*esz)%w /\gas_cell t l 8=panSem.Word(n+n2w 1)%w /\
forall a,a<>(l+n2w 8)%w ->memory t a=memory s a.
Proof.
intros List Size Data N Cap Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")cap /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Ne,Ce in SeqRun;cbn [ValWord word_cmp]in SeqRun;rewrite Low in SeqRun;cbn iota in SeqRun.
rewrite(evaluate_eqn panLang.Skip)in SeqRun;cbn[evaluate_body]in SeqRun.
destruct(return_after_store _ _ _ _ _ _ SeqRun)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval entry _ l (n2w 8) Le) (increment_eval entry _ n (n2w 1) Ne) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word data).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply offset_equal in Eq;try reflexivity;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;repeat split;assumption.
Qed.
Import Qz67 Qz40 Qz8f.
Theorem append_with_spare_slot {F}(s t:state 64 F) ev log l data n cap rv:
code s=guest_table ->has_word s(strlit "e")ev ->has_word s(strlit "log")log ->
gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
gas_cell s l 8=panSem.Word n ->gas_cell s l 16=panSem.Word cap ->w2n n<w2n cap ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
forall a,a<>(l+n2w 8)%w ->a<>(data+n*n2w 8)%w ->memory t a=memory s a.
Proof.
intros C E Lg List Data Count Capacity Space Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(spare_list_slot en z l data n cap (n2w 8) slot eq_refl eq_refl Data Count Capacity Space Call)as(-> & New & Keep) end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
lazymatch type of Put with evaluate(_,?entry)=_=>assert(S:has_word entry(strlit "slot")(data+n*n2w 8)%w)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:has_word entry(strlit "log")log)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg) end.
destruct(stored_word _ u (Var Local(strlit "slot")) (Var Local(strlit "log")) _ _ S L Put)as(_ & _ & Frame).
intros a H J;change(memory u a=memory s a);rewrite Frame by exact J;exact(Keep a H).
Qed.
Definition log_push_entry {F}(s:state 64 F)(l:word 64):=
set_locals((FEMPTY |+ (strlit "l",ValWord l)) |+ (strlit "esz",ValWord(n2w 8)))(dec_clock s).
Definition returning_log_slot {F}(s:state 64 F) l (P:word 64->Prop):=forall z rv,
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
exists ptr,rv=ValWord ptr /\forall a,P a ->a<>ptr /\memory z a=memory s a.
Lemma log_append_after_slot {F}(s t:state 64 F) ev log l rv P:
code s=guest_table ->has_word s(strlit "e")ev ->has_word s(strlit "log")log ->
gas_cell s ev 88=panSem.Word l ->returning_log_slot s l P ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros C E Lg List Push Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Push z slot Call)as(ptr & -> & Keep)end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
lazymatch type of Put with evaluate(_,?entry)=_=>assert(S:has_word entry(strlit "slot")ptr)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:has_word entry(strlit "log")log)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg) end.
destruct(stored_word _ u (Var Local(strlit "slot")) (Var Local(strlit "log")) _ _ S L Put)as(_ & _ & Frame).
intros a A;destruct(Keep a A)as(J & H);change(memory u a=memory s a);rewrite Frame by exact J;exact H.
Qed.
End Qz710.

Module Qz711.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qzef Qz18 Qz2ac Qz1 Qzd4 Qz70f Qz706 Qz710 Qz707 Qzd3.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union:=(function_body guestFn_htab_union_into).
Local Abbreviation append_log:=(function_body guestFn_log_append).




Lemma two_word_entry {F}(s:state 64 F) f x y body args b ls rt:x<>y ->
FLOOKUP guest_table f=Some([(x,One);(y,One)],(body,One)) ->code s=guest_table ->
Qz81.entry_call s f args b ls rt ->b=body /\exists a v,
has_word(set_locals ls(dec_clock s))x a /\has_word(set_locals ls(dec_clock s))y v.
Proof.
intros Diff Fn C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C,Fn in Look.
destruct(_ && _)%bool eqn:Good;[|discriminate Look];injection Look as <- <- <-.
apply andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
repeat match goal with H:snd (_,One)=shape_of ?v |- _=>destruct(shaped_one v(eq_sym H))as(? & ->);clear H end.
split;[reflexivity|exists x1,x0];unfold has_word;cbn[locals set_locals];change(FLOOKUP((FEMPTY |+ (x,ValWord x1)) |+ (y,ValWord x0))x=Some(ValWord x1) /\ FLOOKUP((FEMPTY |+ (x,ValWord x1)) |+ (y,ValWord x0))y=Some(ValWord x0)).
rewrite !FLOOKUP_UPDATE;split;repeat destruct(decide _);congruence.
Qed.
End Qz711.

Module Qz712.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz55 Qz1 Qz18 Qzd4 Qzd3 Qz149 Qz3d2 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Definition clear_return_data:prog 64:=match function_body guestFn_set_retdata with
|Seq(If _ a _) _=>a|_=>panLang.Skip end.
Definition clear_cell i (e:exp 64):=panLang.Store(gas_addr(strlit "ev")i)e.
Example clear_return_shape:clear_return_data=
Seq(clear_cell 144 (Var Global(strlit "evm_empty")))
(Seq(clear_cell 152 (panLang.Const(n2w 0)))
(Seq(clear_cell 216 (panLang.Const(n2w 0))) (panLang.Return(panLang.Const(n2w 0))))).
Proof. reflexivity. Qed.
Theorem clear_return_footprint {F}(s t:state 64 F) ev empty ret:
has_word s(strlit "n")(n2w 0) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros N Ev Empty Run.
lazymatch type of Run with evaluate(?prog,s)=_=>let code:=eval cbn [function_body guestFn_set_retdata body] in prog in change(evaluate(code,s)=(Some(panSem.Return ret),t)) in Run end.
destruct(guarded_returns s t _ clear_return_data _ ret eq_refl Run) as(w & Test & Path).
rewrite(zero_guard_local _ _ _ _ N Test) in Path.
change(evaluate(clear_return_data,s)=(Some(panSem.Return ret),t)) in Path.
rewrite clear_return_shape in Path;unfold clear_cell in Path.
destruct(return_after_store _ _ _ _ _ _ Path) as(u & U & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(v & V & Last).
destruct(return_after_store _ _ _ _ _ _ Last) as(z & Z & End).
assert(T:t=empty_locals z) by(rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-;reflexivity).
subst t.
destruct(store_keeps_bindings _ _ _ _ U) as(_ & Gu).
destruct(store_keeps_bindings _ _ _ _ V) as(_ & Gv).
destruct(store_keeps_bindings _ _ _ _ Z) as(_ & Gz).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by(rewrite Gu;exact Ev).
assert(Ev':FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev)) by(rewrite Gv;exact Eu).
destruct(stored_word s u _ (Var Global(strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 144 Ev) Empty U) as(_ & _ & A).
destruct(stored_word u v _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 152 Eu) eq_refl V) as(_ & _ & B).
destruct(stored_word v z _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 216 Ev') eq_refl Z) as(_ & _ & C).
split;[change(globals z=globals s);congruence|intros a Outside;change(memory z a=memory s a);rewrite C,B,A by(apply Outside;cbn;auto);reflexivity].
Qed.
Import extra.
Import alist.
Import Qz18d Qz173.
Definition clear_at_call:=discard "set_retdata"[Var Local(strlit "empty");panLang.Const(n2w 0)].
Theorem clear_at_call_frame {F}(s t:state 64 F) ev empty:
code s=guest_table ->has_word s(strlit "empty")empty ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(clear_at_call,s)=(None,t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros Code Local Ev Empty E.
destruct(source_work_total statement_steps clear_at_call s) as(k & W).
destruct(discard_returned_grade s t _ _ k E W) as(vs & p & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Local in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L.
destruct (_ && _)%bool eqn:Valid in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(clear_return_footprint entry z ev empty rv) end;try assumption.
unfold has_word;cbn [set_locals locals];vm_compute;reflexivity.
Qed.
End Qz712.

Module Qz713.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz4bc.
Import Qzd2 Qz2b4 Qz492 Qz712 Qz1c.
Lemma zero_message_set_retdata {F}(s t:state 64 F) ev empty:
code s=guest_table ->eval s(child_gas_load 128)=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(message_set_retdata,s)=(None,t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros C Len Ev Empty Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & out & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s(child_gas_load 120))as[ptr|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(clear_return_footprint entry z ev empty out)end;try assumption.
unfold has_word;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
End Qz713.

Module Qz714.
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
Import Qz48e Qz48f Qz491 Qz2b4 Qz2b2 Qz148 Qz48c Qzd4.
Import Qz492 Qz493.
Import asm.
Import Qz494 Qz489 Qz1 Qz42 Qzd1 Qz462.
Lemma raise_before_suffix {F} p q(s t:state 64 F)exn:
code s=guest_table ->@avoids_evm_error F q ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:B;[exact E|exfalso;exact(Safe _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E)].
Qed.
End Qz714.

Module Qz715.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dd Qz2dc Qz17b Qz17a Qz16f Qz81 Qz8f.
Import Qz325 Qz2b2.
Lemma decl_raised_site {F} root(start s t:state 64 F) key sh e q exn:
reached root start (Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists val last,eval s e=Some val /\reached root start q (set_var key val s) /\
evaluate(q,set_var key val s)=(Some(Exception(strlit "EvmErr")exn),last).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|] eqn:V;[|discriminate E].
destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(q,_)) as[r u] eqn:R;injection E as -> _;exists v,u;split;[reflexivity|split;[eapply reached_child;[exact At|apply dec_run;assumption]|exact R]].
Qed.
Lemma raised_after_assign {F} vk k e q (s t:state 64 F) exn:
evaluate(Seq(Assign vk k e)q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists u,evaluate(Assign vk k e,s)=(None,u) /\evaluate(q,u)=(Some(Exception(strlit "EvmErr")exn),t) /\
(vk=Global ->locals u=locals s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign vk k e,s)) as[[r|]u] eqn:R.
- rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;congruence.
- exists u;split;[reflexivity|split;[exact E|intro G;subst vk]].
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;injection R as <-;reflexivity.
Qed.
Theorem exceptional_message_dispatch {F}(s t:state 64 F) rec kind exn:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell s rec 16=panSem.Word kind ->kind<>n2w 2 ->
evaluate(finish_body,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists d z,reached finish_body s finish_dispatch d /\has_word d(strlit "kind")kind /\evaluate(finish_dispatch,d)=(Some(Exception(strlit "EvmErr")exn),z).
Proof.
intros Cur Kind NC E;pose proof(reached_root finish_body s) as At.
Ltac open_field At E value read :=
let z:=fresh "last" in let Site:=fresh "site" in let T:=fresh "tail" in
destruct(decl_raised_site _ _ _ _ _ _ _ _ _ At E) as(value & z & read & Site & T);clear E At;rename T into E;rename Site into At.
open_field At E r R;change(FLOOKUP(globals s)(strlit "cur_cont")=Some r) in R;rewrite Cur in R;injection R as <-.
open_field At E child C;open_field At E parent P;open_field At E k K.
lazymatch type of K with eval ?st _=Some _=>assert(Re:has_word st(strlit "rec")rec) by(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(record_value st rec 16 kind k Re Kind K) as -> end.
do 7(let x:=fresh "field" in let B:=fresh "read" in open_field At E x B).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
assert(Ke:has_word entry(strlit "kind")kind) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Skip:evaluate(creation_finish_prefix,entry)=(None,entry)).
{ assert(G:eval entry(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite Ke;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity. }
rewrite evaluate_eqn;cbn [evaluate_body creation_finish_prefix drop_declarations function_body guestFn_finish_child body];rewrite G;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of E with evaluate(Seq ?first ?q,entry)=_=>change first with creation_finish_prefix in E;pose proof(reached_child _ _ _ _ _ _ At (seq_right_run creation_finish_prefix q _ _ Skip)) as A1 end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,Skip in E.
destruct(raised_after_assign _ _ _ _ _ _ _ E) as(u & Ev & Tail & Lu).
pose proof(reached_child _ _ _ _ _ _ A1 (seq_right_run _ _ _ _ Ev)) as A2.
destruct(raised_after_assign _ _ _ _ _ _ _ Tail) as(d & Prev & Dispatch & Ld).
lazymatch type of Dispatch with evaluate(_,d)=(_,?z)=>exists d,z end;split;[exact(reached_child _ _ _ _ _ _ A2 (seq_right_run _ _ _ _ Prev))|split;[unfold has_word;rewrite(Ld eq_refl),(Lu eq_refl);exact Ke|exact Dispatch]].
Qed.
End Qz715.

Module Qz716.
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
Import Qz4c4 Qz7 Qz494.
Import Qzf7 Qz1c7 Qz6ff Qz714 Qz715.
Definition message_flag_argument n:exp 64:=panLang.RStruct[panLang.Const(n2w n);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
End Qz716.

Module Qz717.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz611 Qz4e8.
Lemma mapped_handler_root {F}(s t:state 64 F) ev rec err ret:
mapped s ->empty_word s ->singleton_root s ev rec ->w2n rec+104<=w2n ev ->handler_frame_cells ev ->
has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->singleton_root t ev rec.
Proof.
intros M [empty Empty] (Ev & Rec & Tag) Sep (Room & Access) Err Run.
pose proof(proj1 M) as C.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
pose proof(handler_writes_only s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Safe.
destruct(handler_stops_pc s t ev rec ret C Ev Rec Run) as (Et & Ct & Off).
split;[exact Et|split;[exact Ct|unfold gas_cell;rewrite Safe;[exact Tag|split]]].
- intros j J Eq;apply(f_equal w2n) in Eq;destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !frame_address in Eq by lia;lia.
- intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq.
Qed.
Lemma startup_tail_root {F}(s t:state 64 F) ev rec ret:singleton_root s ev rec ->
evaluate(startup_tail,s)=(Some(panSem.Return ret),t) ->singleton_root t ev rec.
Proof.
intros(E & R & Tag) Run;destruct(startup_tail_writes s t rec ret R Run) as(G & [Eq|(_ & Keep)]);
unfold singleton_root;rewrite G;split;[exact E|split;[exact R|]|exact E|split;[exact R|]];unfold gas_cell.
- rewrite Eq;exact Tag.
- rewrite Keep;[exact Tag|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qz717.

Module Qz718.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Theorem frame_open_places_fresh_log_buffer {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\
fresh_frame_logs t child /\
(forall header buffer,gas_cell t child 88=panSem.Word header ->gas_cell t header 0=panSem.Word buffer ->
w2n rec+104<=w2n buffer).
Proof.
intros Map Ev Cont K Msg E.
destruct(frame_open_record_order s t ret (proj1 Map) E) as(_ & saved & CurSaved & EndOrder).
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
destruct (frame_new_publishes_logs entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & l & data & (fp & sp & Fp & Sp & Ord) & Buf & Head & Pub & D & N & Cap).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n data) /\ (forall a,w2n data<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_above_cursor v z data child parent kind msg ret Cv (ex_intro _ fp (ex_intro _ sp (conj Fp(conj Sp Ord)))) (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as((ptr & Cur & Gap) & Keep).
change(FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord saved)) in CurSaved.
rewrite Cur in CurSaved;injection CurSaved as <-.
exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[lia|split;[exact Cells|]]]]].
assert(Fields:gas_cell z child 88=panSem.Word l /\ gas_cell z l 0=panSem.Word data /\
gas_cell z l 8=panSem.Word(n2w 0) /\ gas_cell z l 16=panSem.Word(n2w 4)).
{ pose proof(proj1 Cells)as Room;unfold gas_cell in *.
rewrite !Keep by(rewrite frame_slot_offset by lia;lia);auto. }
split.
- exists l,data;split.
+ destruct EndOrder as(lo & cursor & L & S & O).
exists lo,cursor;split;[exact L|split;[exact S|lia]].
+ exact(conj Buf(conj Head Fields)).
- change(forall header buffer,gas_cell z child 88=panSem.Word header ->
gas_cell z header 0=panSem.Word buffer ->w2n ptr+104<=w2n buffer).
destruct Fields as(H & B & _);intros header buffer PubHeader PubBuffer.
rewrite H in PubHeader;injection PubHeader as <-.
rewrite B in PubBuffer;injection PubBuffer as <-;exact Gap.
Qed.

Theorem frame_open_publishes_logs {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\
handler_frame_cells child /\fresh_frame_logs t child.
Proof.
intros M Parent Cont Kind Msg Run.
destruct(frame_open_places_fresh_log_buffer s t parent kind msg ret M Parent Cont Kind Msg Run)
as(child & rec & Value & Active & Current & Gap & Cells & Logs & _).
exists child,rec;exact(conj Value(conj Active(conj Current(conj Gap(conj Cells Logs))))).
Qed.
End Qz718.

Module Qz719.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qz50 Qzf2 Qzd3 Qz4e8 Qz718 Qz378 Qz6b1 Qz2c2 Qz3de Qz706.
Definition empty_collection (child:word 64)(field:N)(handle:word 64)(count:N):heap_assertion:=
separating_conjunction (word_points_to (child+n2w field)%w (panSem.Word handle))
(word_points_to (handle+n2w count)%w (panSem.Word(n2w 0))).
End Qz719.

Module Qz71a.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4.

Import Qz149 Qz3b9 Qz3c3 Qz50.
Import Qz483 Qz485 Qz81 Qze3.
Import Qzde Qz4a Qza1 Qz378 Qz719 Qz486.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->outside_refund parent a.
Proof. intros P Low i [<-|[<-|[<-|[<-|[]]]]] Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
disjoint_cells(cells(empty_collection child field handle count))(fun a=>~outside_refund parent a).
Proof.
intros Fd H Kid P a [A|A] Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz71a.

Module Qz71b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qz18 Qz2ac Qz705 Qz325 Qz704 Qz3d2 Qz3be Qz2ec Qzde Qzd3 Qzd4 Qz1 Qz706 Qz707 Qz711.
Open Scope N_scope.
Import Qz2b4 Qz4b7 Qzd2 Qz713.
Import Qz716 Qz6ff Qz3b9 Qz1c Qz492 Qz67 Qze3 Qz7.
Import Qz71a Qz2b2 Qz719 Qz378 Qz486 Qz149 Qz4e8 Qz8c Qz1 Qz42 Qz3e4 Qz17c Qz3de Qz2c2.
Definition parent_result_bank {F}(s:state 64 F) parent prev tail:=
exists base sp cap,gas_cell s parent 8=panSem.Word base /\gas_cell s parent 16=panSem.Word sp /\
gas_cell s parent 232=panSem.Word cap /\operand_region parent prev tail base (w2n cap) /\
w2n base+32*w2n cap<=w2n parent /\(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base).



Definition parent_push_fits {F}(s:state 64 F) parent:=
cell_nat s parent 16<cell_nat s parent 232 /\cell_nat s parent 232<=1024.
End Qz71b.

Module Qz71c.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2af Qz81 Qz7f Qz18 Qz10 Qzc Qz2 Qz290 Qz2ae Qzb3 Qz2a6 Qz80 Qze3.




Definition row_cost parts price cap:=statement_steps(sort_loop parts)+(statement_steps(sort_loop parts)+price)*cap.












Definition sort_leaf:=normal_quote bal_fixed.
















Lemma reached_bal_fixed {F} root (start:state 64 F):reached_env root start bal_fixed.
Proof. intros f ps p sh n D P;apply everywhere_reached;exact(bal_fixed_sound _ _ _ _ _ D P). Qed.
End Qz71c.

Module Qz71d.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Definition sorted_bal_price:=132929320797970262577678941402512095582802719571570566222120353650213929670336130.
End Qz71d.

Module Qz71e.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1b6 Qz13b Qzc8 Qzc7 Qz80 Qzb Qzcf Qzc Qz7f Qz76 Qz3 Qz5.
Open Scope N_scope.
Import Qzb7 Qz12.
Import panSem.
Import Qz2a4 Qz29b Qz81.
Definition incorporation_calls (builder merge:N) f :=
if decide (f=strlit "update_builder_from_tx") then Some builder else
if decide (f=strlit "merge_tx_into_block") then Some merge else None.
Definition incorporation_quote a b := normal_quote (incorporation_calls a b) (function_body guestFn_incorporate_tx_into_block).
Definition incorporation_work := 6+builder_work+block_merge_work.
Example checked_incorporation_quote : incorporation_quote builder_work block_merge_work=Some incorporation_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table builder_work block_merge_work.
End Qz71e.

Module Qz71f.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c.
Import Qz19d.
Import Qz429 Qz29d Qz71e Qz1c7 Qz29c Qz173 Qz1c2 Qz175 Qz81 Qzf7 Qzf Qze3.






Lemma loop_enters_children {F} root (start s u:state 64 F):
reached root start tx_loop s -> enters_loop tx_guard s=true -> evaluate(tx_iteration,dec_clock s)=(None,u) ->
reached root start tx_iteration (dec_clock s) /\ reached root start tx_loop u.
Proof.
intros R G B;unfold enters_loop in G;destruct (eval s tx_guard) as [[[w]|xs|name xs]|] eqn:E;try discriminate.
apply Bool.andb_true_iff in G as [W C];apply Bool.negb_true_iff in W,C.
assert (NZ:w<>n2w 0) by (intro Z;assert (K:bool_decide(w=n2w 0)=true) by (apply bool_decide_spec;exact Z);congruence).
apply N.eqb_neq in C;split;eapply reached_child;[exact R|eapply while_body_run;eassumption|exact R|eapply while_next_run;[exact E|exact NZ|exact C|exact B|auto]].
Qed.
End Qz71f.

Module Qz720.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Definition message_allowance:N:=10^84.






Import Qze3 Qz1ee Qz80 Qzf Qz8c Qz71f.
Definition funded_tx_price:=1000112028846695001929367370082075473716311182235668055207327392641676291952559524081.


Local Opaque funded_tx_price full_incorporation_work message_allowance helper_lookup sender_table hash_precompile_table.
End Qz720.

Module Qz721.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Definition root_startup:N:=124210561694904738394287987533624904424673504085473053728019226858.
Definition driver_allowance:N:=10^83.
Definition message_seed_at (driver:N):=depth_table |+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",root_startup) |+ (strlit "run_frames",driver).
Definition message_helpers:=List.map strlit ["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"sk_make";"destroy_storage";"mark_account_created";"set_code";"create_finish";"process_message";"process_create_message";"process_message_call"].
Definition message_table_at driver:=fold_left add_counted_call message_helpers (message_seed_at driver).


Import Qzcf Qzb Qz76 Qzb7 Qz80 Qz1d6 Qz303 Qz2ad Qz2f5 Qz63 Qz1 Qz7f.
Import alignment.


Example startup_budget_checked:entry_quote bounded_inverse_dispatch=Some root_startup.
Proof. vm_compute;reflexivity. Qed.


Definition message_price:=100000000000006633708566941265225960334252841913512099404139368265464129407674541329.


Local Opaque depth_table root_startup driver_allowance guest_table function_body.
End Qz721.

Module Qz722.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz721 Qz1b3 Qz1b4 Qz161 Qz162 Qz7f Qz76 Qz1d6 Qz80 Qz280 Qzc Qzb.
Definition frame_helpers:=List.map strlit [
"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";
"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";
"op_create2";"op_staticcall";"op_dispatch";"rollback_child_access";"finish_child";"frame_epilogue"].












Local Opaque depth_table root_startup guest_table function_body witness_decode_work truncate_cost.
End Qz722.

Module Qz723.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Qz369 Qzb3 Qzc7 Qz80 Qz2d8 Qz1d6 Qz76 Qzb7 Qz1ee Qz7b.
Definition loop_extra p ticks cap :=(4+segment_price p ticks)*cap.








Definition packed_delete_cost:=635392250123051364570218746521627260942264.
Definition bounded_fill_cost:=1759453929110314608297175695559076690031691968793.




Local Opaque trie_ops_table segment_price guest_table evaluate.
End Qz723.

Module Qz724.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Section Prices.
Variables message_price transaction_price:N.









Local Opaque sorted_bal_price guest_table.


End Prices.
End Qz724.

Module Qz725.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz721 Qz1b3 Qz1b4 Qz161 Qz162 Qz7f Qz76 Qz1d6 Qz80 Qzc Qzb.
Import Qz722 Qz195 Qz2e2 Qz720 Qz280.
Definition decoder_frame_seed decoder:=(depth_table |+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",root_startup))
|+ (strlit "decode_witness_to_mpt",decoder) |+ (strlit "htab_truncate",8+truncate_cost (2^64)).
Definition decoder_frame_table decoder:=fold_left add_counted_call frame_helpers (decoder_frame_seed decoder).
Definition decoder_frame_quote decoder:=normal_quote(normal_lookup(decoder_frame_table decoder)) frame_iteration.
Definition ordered_row:=119469884980701789605477632950083535237207400645992190756097592688675.
Example ordered_row_checked:decoder_frame_quote public_decoder_work=Some ordered_row.
Proof. vm_compute;reflexivity. Qed.
Local Opaque depth_table root_startup guest_table function_body witness_decode_work truncate_cost.
End Qz725.

Module Qz726.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz18 Qzb Qz5 Qz3 Qzcb Qz1f7 Qz1fc Qz202.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qz204 Qza Qzc Qz9 Qz203 Qzcc Qz9a Qz4 Qz107.
Local Opaque guest_table evaluate.
Lemma host_decode_decl:FLOOKUP guest_table(strlit "decode_host_input")=Some([], (function_body guestFn_decode_host_input,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma oversized_input_call_stops input (s t:state 64 HostMemory):
mapped s ->oversized_host input s ->evaluate(input_call,s)<>(None,t).
Proof.
intros M Big E;unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- unfold lookup_code in L;rewrite host_decode_decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
eapply(oversized_decode_no_return input (set_locals ls(dec_clock s)));[exact M|exact Big|exact B].
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_ && _)%bool;[|discriminate].
eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
Definition oversized_main_suffix_price:=1+(statement_steps input_call+(oversized_host_price+failed_output_price)+0).
Lemma oversized_main_suffix_work input (s:state 64 HostMemory) tail:
mapped s ->oversized_host input s -> work_at s (Seq input_call tail) oversized_main_suffix_price.
Proof.
intros M Big;apply seq_after_work.
- apply handled_call_work;[exact M| |exact failed_output_work].
intros ps p ret ls Fn;rewrite host_decode_decl in Fn;injection Fn as _ <- _.
exact(oversized_decode_host_work input (set_locals ls(dec_clock s)) M Big).
- intros mid E;exact(False_rect _ (oversized_input_call_stops input s mid M Big E)).
Qed.
End Qz726.

Module Qz727.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz18 Qz63 Qz75.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition host_effect {F} (initial:ffi.ffi_state F) p := forall (s t:state 64 F) r,mapped s -> panSem.ffi s=initial ->
evaluate(p,s)=(r,t) -> successful r -> panSem.ffi t=initial.
Definition host_call_effect {F} (initial:ffi.ffi_state F) f := forall (vs:list (panSem.v 64)) p ls sh,lookup_code guest_table f vs=Some(p,(ls,sh)) ->
forall (s t:state 64 F) v,mapped s -> panSem.ffi s=initial -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> panSem.ffi t=initial.
Definition host_env {F} initial allow := forall f,allow f=true -> @host_call_effect F initial f.
Import finite_map.
Import string.

Definition inert_primitive (p:prog 64) := match p with
| Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint host_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>host_check allow a && host_check allow b
| Dec _ _ _ b|While _ b=>host_check allow b
| DecCall _ _ f _ b=>allow f && host_check allow b
| panLang.Call (Some(None,None)) f _|panLang.Call None f _=>allow f
| panLang.Call (Some(Some(k,key),None)) f _=>allow f
| _=>inert_primitive p end.
Lemma inert_host {F} initial p : inert_primitive p=true -> @host_effect F initial p.
Proof.
destruct p;cbn [inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat first [solve [injection E as <- <-;exact A]|

match type of E with context [match ?x with _=>_ end]=>destruct x end].
all: injection E as <- <-;destruct v;exact A.
Qed.

Lemma while_host {F} initial g b : @host_effect F initial b -> @host_effect F initial (While g b).
Proof.
intros P s;remember (clock s) as fuel eqn:K;revert s K;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (bool_decide _);[injection E as <- <-;exact A|].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as Le;cbn [dec_clock clock set_clock] in Le.
destruct o as [exit|];[destruct exit|];try solve [injection E as <- <-;eapply (P (dec_clock s) _ _ M A B);exact Ok || exact I];try solve [injection E as <- <-;contradiction].
all: exact (IH (clock u) ltac:(lia) u eq_refl t r (mapped_preserved _ _ _ _ B M) (P (dec_clock s) _ _ M A B I) E Ok).
Qed.

Lemma host_check_sound {F} initial allow : @host_env F initial allow -> forall p,host_check allow p=true -> @host_effect F initial p.
Proof.
intros Env p;induction p;cbn [host_check];try apply inert_host;try apply IHp;try (intros Check;apply while_host,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact (IHp Check u0 _ _ M A B Ok) end.
- apply Bool.andb_true_iff in Check as [CL CR];destruct (evaluate(p1,st)) as [[r1|] u] eqn:B;[injection E as <- <-;exact (IHp1 CL _ _ _ M A B Ok)|].
exact (IHp2 CR _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 CL _ _ _ M A B I) E Ok).
- apply Bool.andb_true_iff in Check as [CL CR];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 CL _ _ _ M A E Ok)|exact (IHp2 CR _ _ _ M A E Ok)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as [[[[kind key]|] [handler|]]|];try destruct handler as [tag [slot handler]];cbn [inert_primitive] in Check;try discriminate Check.
all: destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
all: pose proof (Env _ Check _ _ _ _ L (dec_clock st) u _ M A B) as Post;destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;first [exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as [C1 C2];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact (IHp C2 tail_state _ _ (mapped_preserved _ _ _ _ B M) (Env _ C1 _ _ _ _ L (dec_clock st) _ _ M A B) Tail Ok) end.
Qed.

Import finite_map.
Import string.
Definition add_host_routine (allow:mlstring->bool) f :=
match FLOOKUP guest_table f with
| Some (_,(p,_))=>if host_check allow p then fun name=>if decide (name=f) then true else allow name else allow
| None=>allow end.
Lemma extend_host_env {F} initial allow f : @host_env F initial allow -> @host_env F initial (add_host_routine allow f).
Proof.
intros Env;unfold add_host_routine;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Decl;[|exact Env].
destruct (host_check allow body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact (host_check_sound initial allow Env body Check st t _ M A Run I) end.
Qed.
End Qz727.

Module Qz728.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz727 Qz76 Qz49 Qz204 Qza Qz3 Qz5.
Open Scope N_scope.
Definition startup_host_allow:=fold_left add_host_routine startup_helpers (fun f=>bool_decide(f=strlit "trap_with")).
Lemma startup_host_sound {F} initial:@host_env F initial startup_host_allow.
Proof.
apply(fold_property add_host_routine (@host_env F initial) (extend_host_env initial)).
intros f T;apply bool_decide_spec in T;subst f;intros vs p ls sh L s t v M H R.
unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exfalso;exact(trap_excludes_return _ _ _ R).
Qed.
Fixpoint prefix_host_check fuel (p:prog 64):=match fuel,p with
|S n,Seq a b=>host_check startup_host_allow a && prefix_host_check n b
|_,_=>true end.
Example startup_host_checked:prefix_host_check 14 (function_body guestFn_main)=true.
Proof. vm_compute;reflexivity. Qed.
Example clear_host_checked:host_check startup_host_allow clear_z32=true.
Proof. vm_compute;reflexivity. Qed.
End Qz728.

Module Qz729.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz18 Qzb Qz5 Qz3 Qzcb Qz1f7 Qz1fc Qz202.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qz204 Qza Qzc Qz9 Qz203 Qzcc Qz9a Qz4 Qz107.
Local Opaque guest_table evaluate.
Import Qz726 Qz728 Qz727 Qz223 Qz1f8 Qz204 Qz80 Qzc7 Qz7f Qz75 Qz18 Qz7 Qzb5 Qzcd Qz1a5 Qz194 Qz193 Qz1f7 Qz67 Qz147 Qz167.
Lemma same_oversize input (s t:state 64 HostMemory):oversized_host input s ->
panSem.ffi t=panSem.ffi s ->sh_memaddrs t=sh_memaddrs s ->oversized_host input t.
Proof. intros (O & H & D & B) E S;unfold oversized_host;rewrite E,S;auto. Qed.
Definition oversized_at input p n:=forall s,mapped s ->oversized_host input s ->work_at s p n.
Lemma host_prefix_work input fuel p tail a b:
prefix_host_check fuel p=true ->fine_prefix fuel (normal_lookup entry_prices) p=(Some a,tail) ->
oversized_at input tail b ->oversized_at input p (a+b).
Proof.
revert p tail a b;induction fuel as [|n IH];intros p tail a b Safe Q Right.
- injection Q as <- <-;exact Right.
- destruct p;try(injection Q as <- <-;exact Right).
cbn [prefix_host_check] in Safe;apply Bool.andb_true_iff in Safe as [Left Rest].
cbn [fine_prefix] in Q;destruct(fine_prefix n (normal_lookup entry_prices) p2) as [[v|] q] eqn:T;
destruct(normal_quote (normal_lookup entry_prices) p1) as [w|] eqn:V;try discriminate Q;injection Q as <- <-.
change(oversized_at input (Seq p1 p2) (1+(w+v)+b)).
replace(1+(w+v)+b) with (1+(w+(v+b))) by lia.
intros s M Big;apply seq_after_work.
+ intros r t k;exact(normal_quote_sound _ entry_prices_sound _ _ V s r t k M).
+ intros u E;destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _).
apply(IH _ _ _ _ Rest T Right u (mapped_preserved _ _ _ _ E M)).
apply(same_oversize _ s u Big);[exact(host_check_sound _ _ (startup_host_sound (panSem.ffi s)) p1 Left s u None M eq_refl E I)|exact Sh].
Qed.
Lemma oversized_alloc_prefix input key args tail n:
oversized_at input tail n -> oversized_at input (DecCall key One (strlit "alloc") args tail)
(statement_steps(DecCall key One (strlit "alloc") args tail)+(84+n)).
Proof.
intros Tail s M H;apply declaration_call_work_at with (post:=oversized_host input);[exact M| |].
- intros ps p ret ls D;rewrite alloc_lookup_fields in D;injection D as <- <- <-;split.
+ intros r t k;exact(normal_quote_sound _ trap_price_sound (function_body guestFn_alloc) 84 eq_refl (set_locals ls(dec_clock s)) r t k M).
+ intros v u E;destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _).
apply(same_oversize input s u H);[exact(alloc_return_ffi (set_locals ls(dec_clock s)) u v (proj1 M) E)|exact Sh].
- intros u ls Mu Hu;exact(Tail (set_locals ls u) Mu Hu).
Qed.
Lemma oversized_local_prefix input key tail n:
oversized_at input tail n ->oversized_at input (Dec key One (panLang.Const(words.n2w 0)) tail) (2+n).
Proof. intros Tail s M H r t k E G W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E G W);intros v _ u o j;exact(Tail (set_var key v s) M H o u j). Qed.
Lemma full_oversized_main input:oversized_at input (function_body guestFn_main) (startup_fine_price+1845).
Proof.
apply(host_prefix_work input 14 _ _ _ _ startup_host_checked checked_startup_prefix).
change(oversized_at input main_work (2+(84+(2+(84+(1+(299+(2+(2+oversized_main_suffix_price))))))))).
unfold main_work;apply oversized_alloc_prefix,oversized_alloc_prefix.
intros s M Big;apply(seq_after_work _ _ _ 299 (2+(2+oversized_main_suffix_price))).
- exact(clear_call_steps s (local_arg "z32") (panLang.Const(words.n2w 32)) 32 M eq_refl ltac:(vm_compute;reflexivity)).
- intros u E;destruct(evaluate_invariants _ _ _ _ E) as (_ & Sh & _).
pose proof(same_oversize input s u Big (host_check_sound _ _ (startup_host_sound (panSem.ffi s)) _ clear_host_checked s u None M eq_refl E I) Sh) as Hu.
exact(oversized_local_prefix input _ _ _ (oversized_local_prefix input _ _ _ (fun st Map B=>oversized_main_suffix_work input st after_decode Map B)) u (mapped_preserved _ _ _ _ E M) Hu).
Qed.
End Qz729.

Module Qz72a.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qz18 Qzb Qz5 Qz3 Qzcb Qz1f7 Qz1fc Qz202.
Open Scope N_scope.

Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qz204 Qza Qzc Qz9 Qz203 Qzcc Qz9a Qz4 Qz107.
Local Opaque guest_table evaluate.
Import Qz726 Qz728 Qz727 Qz223 Qz1f8 Qz204 Qz80 Qzc7 Qz7f Qz75 Qz18 Qz7 Qzb5 Qzcd Qz1a5 Qz194 Qz193 Qz1f7 Qz67 Qz147 Qz167.
Import Qz729 Qz278 Qz1e Qz227 Qz11 Qz10 Qz23.
Definition oversized_entry_price:=1+(startup_fine_price+1845).
Lemma entry_ffi_decls {F} ds (s t:state 64 F):
evaluate_decls s ds=Some t ->panSem.ffi t=panSem.ffi s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Import list.
Local Opaque main_body guestAst startup_fine_price.
Lemma oversized_entry_work input (s:state 64 HostMemory):mapped s ->oversized_host input s ->
Qzcb.work_at s Qz1e.entry_call oversized_entry_price.
Proof.
intros M Big r t k E Good W;unfold Qz1e.entry_call in E,W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;cbn [extra.OPT_MMAP] in W.
unfold lookup_code in E,W;rewrite (proj1 M),entry_declaration in E,W.
cbn [LENGTH MAP ZIP List.map] in E,W.
lazymatch type of W with context[if ?test then Some (main_body,_) else None]=>destruct test eqn:Valid end;[|injection W as <-;change(1<=1+(startup_fine_price+1845));lia].
destruct(clock s=?0);[injection W as <-;change(1<=1+(startup_fine_price+1845));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(main_body,?st)]=>set(callee:=st) in * end.
destruct(evaluate(main_body,callee)) as [res u] eqn:Run.
destruct(source_work_total statement_steps main_body callee) as [j J];rewrite J in W.
assert(NT:res<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
pose proof(full_oversized_main input callee M Big res u j Run NT J) as B.
destruct res as [exit|];[destruct exit|];injection W as <-;change(1+(j+0)<=1+(startup_fine_price+1845));lia.
Qed.
Theorem oversized_input_work input out:1073741808<guest_input_length input ->
input_work_budget input out oversized_entry_price.
Proof.
intros Big ctxt s0 k res t j C D E O W.
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(entry_ffi_decls _ _ _ D) as Ffi.
assert(H:oversized_host input (set_clock k s0)).
{ unfold oversized_host;change(panSem.ffi(set_clock k s0)) with (panSem.ffi s0);rewrite Ffi;repeat split;[exact(entry_shared_decls _ _ _ D)|exact Big]. }
exact(oversized_entry_work input _ M H res t j E ltac:(intros ->;exact O) W).
Qed.
End Qz72a.

Module Qz72b.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz290 Qzc Qz10 Qz173.
Definition transaction_count_cap:N:=18446744073709551615.
Definition counted_rows processing:=(row_fixed+processing)*transaction_count_cap.
End Qz72b.

Module Qz72c.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2af Qz2 Qz290.
Section MergeCursors.
Variables (i j:mlstring).
Definition cursor_slots {F} (s:state 64 F) a b:=has_word s i a /\ has_word s j b.
Definition advances_one {F} p:=forall (s t:state 64 F) a b,cursor_slots s a b ->evaluate(p,s)=(None,t) ->
cursor_slots t (a+n2w 1)%w b \/ cursor_slots t a (b+n2w 1)%w.
Lemma fixed_strides {F} p x y (s t:state 64 F) a b:
framed_stride i p=Some x ->framed_stride j p=Some y ->cursor_slots s a b ->evaluate(p,s)=(None,t) ->
cursor_slots t (a+n2w x)%w (b+n2w y)%w.
Proof.
intros X Y (A & B) E;pose proof(framed_stride_sound i p x X s a A) as I;
pose proof(framed_stride_sound j p y Y s b B) as J;rewrite E in I,J;split;assumption.
Qed.
Lemma advance_fixed {F} p:(framed_stride i p=Some 1 /\ framed_stride j p=Some 0) \/
(framed_stride i p=Some 0 /\ framed_stride j p=Some 1) ->@advances_one F p.
Proof.
intros [(X & Y)|(X & Y)] s t a b Slots E;
pose proof(fixed_strides p _ _ s t a b X Y Slots E) as D;rewrite(proj1 WORD_ADD_0) in D;auto.
Qed.
Lemma advance_choice {F} g p q:@advances_one F p ->@advances_one F q ->@advances_one F (If g p q).
Proof.
intros P Q s t a b Slots E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma advance_framed_tail {F} p q:@advances_one F p ->framed_stride i q=Some 0 ->framed_stride j q=Some 0 ->
@advances_one F (Seq p q).
Proof.
intros P X Y s t a b Slots E;destruct(seq_done _ _ _ _ E) as (u & Head & Tail).
destruct(P _ _ _ _ Slots Head) as [Step|Step];
pose proof(fixed_strides q 0 0 u t _ _ X Y Step Tail) as D;rewrite !(proj1 WORD_ADD_0) in D;auto.
Qed.
Lemma slots_enter {F} (s t:state 64 F) k v a b:k<>i ->k<>j ->cursor_slots s a b ->
cursor_slots(set_var k v(set_locals(locals s)t)) a b.
Proof.
intros I J (A & B);unfold cursor_slots,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);intuition congruence.
Qed.
Lemma slots_leave {F} (s t:state 64 F) k a b:k<>i ->k<>j ->cursor_slots t a b ->cursor_slots(leave_local s t k) a b.
Proof. intros I J (A & B);split;apply leave_word;assumption. Qed.
Lemma advance_decl {F} k sh e p:k<>i ->k<>j ->@advances_one F p ->@advances_one F(Dec k sh e p).
Proof.
intros I J P s t a b Slots E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & V & Tail & ->).
assert(Inside:cursor_slots (set_var k v s) a b) by exact(slots_enter s s k v a b I J Slots).
destruct(P _ _ _ _ Inside Tail);[left|right];apply slots_leave;assumption.
Qed.
Lemma advance_binding {F} k sh fn args p:k<>i ->k<>j ->@advances_one F p ->@advances_one F(DecCall k sh fn args p).
Proof.
intros I J P s t a b Slots E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & _ & _ & _ & Tail & ->).
destruct(P _ _ _ _ (slots_enter s z k val a b I J Slots) Tail);[left|right];apply slots_leave;assumption.
Qed.
End MergeCursors.
Theorem merge_advances {F}:@advances_one (strlit "i")(strlit "j") F (snd merge_parts).
Proof.
do 2 (apply advance_decl;[discriminate|discriminate|]).
apply advance_binding;[discriminate|discriminate|].
apply advance_framed_tail;[|reflexivity|reflexivity].
apply advance_choice;apply advance_fixed;[left|right];split;reflexivity.
Qed.
End Qz72c.

Module Qz72d.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2af Qz2 Qz290.
Import Qz72c Qzb3 Qz71c Qz7f Qz81 Qz18 Qzc Qz10 Qz1dc Qzf.
Definition signed_local a b:exp 64:=Cmp Less (Var Local(strlit a))(Var Local(strlit b)).
Definition test_nonzero (e:exp 64):=Cmp NotEqual (Const(n2w 0)) e.
Definition both_taken (p q:exp 64):=Op And [test_nonzero p;test_nonzero q].
Lemma both_taken_sound {F} (s:state 64 F) p q w:
eval s(both_taken p q)=Some(ValWord w) ->w<>n2w 0 ->
exists a b,eval s p=Some(ValWord a) /\ eval s q=Some(ValWord b) /\ a<>n2w 0 /\ b<>n2w 0.
Proof.
cbn [both_taken test_nonzero eval extra.OPT_MMAP].
destruct(eval s p) as [[[a]| | ]|] eqn:P;try discriminate.
destruct(eval s q) as [[[b]| | ]|] eqn:Q;try discriminate.
intros E W;exists a,b;split;[reflexivity|split;[reflexivity|]].
split;intro Z;subst;apply W;clear W.
- cbn [ValWord word_cmp] in E;change (bool_decide(n2w 0=n2w 0:>word 64)) with true in E.
destruct(bool_decide(n2w 0=b)) in E;change (Some(ValWord(n2w 0))=Some(ValWord w)) in E;injection E as <-;reflexivity.
- cbn [ValWord word_cmp] in E;change (bool_decide(n2w 0=n2w 0:>word 64)) with true in E.
destruct(bool_decide(n2w 0=a)) in E;change (Some(ValWord(n2w 0))=Some(ValWord w)) in E;injection E as <-;reflexivity.
Qed.
Definition signed_cursor_sum {F} (s:state 64 F):=
ordered_index signed_index s (strlit "i")+ordered_index signed_index s (strlit "j").
Definition merge_limit:=2*(dimword 64-1).
Lemma merge_guard_slots {F} (s:state 64 F) w:eval s (fst merge_parts)=Some(ValWord w) ->w<>n2w 0 ->
exists a b,cursor_slots (strlit "i")(strlit "j") s a b /\ signed_index a<dimword 64-1 /\ signed_index b<dimword 64-1.
Proof.
intros G Nz;destruct(both_taken_sound s (signed_local "i" "mid")(signed_local "j" "right") w G Nz)
as (x & y & X & Y & Nx & Ny).
destruct(signed_guard_taken _ _ _ _ X Nx) as (a & A & I).
destruct(signed_guard_taken _ _ _ _ Y Ny) as (b & B & J).
exists a,b;exact(conj(conj A B)(conj I J)).
Qed.

Lemma signed_cursor_values {F} (s:state 64 F) a b:cursor_slots(strlit "i")(strlit "j") s a b ->
signed_cursor_sum s=signed_index a+signed_index b.
Proof.
intros(A & B);unfold signed_cursor_sum;rewrite(ordered_index_word _ _ _ _ A),(ordered_index_word _ _ _ _ B);reflexivity.
Qed.
Theorem merge_loop_work {F} root (start:state 64 F) price:
reached_budget root start (snd merge_parts) price ->
reached_budget root start (sort_loop merge_parts) (row_cost merge_parts price merge_limit).
Proof.
intros Cost s r t k Site M E Good W;set(rank:=fun st:state 64 F=>merge_limit-signed_cursor_sum st).
eapply N.le_trans with (m:=row_cost merge_parts price (rank s));[|unfold row_cost,rank;nia].
eapply(ranked_fine_work statement_steps (fst merge_parts)(snd merge_parts)
(fun st n=>reached root start (sort_loop merge_parts) st /\ mapped st /\ n=rank st) price);
[|exact(conj Site(conj M eq_refl))|exact E|exact Good|exact W].
intros st n v res u (Here & Map & ->) G NZ Fuel B Nt.
destruct(merge_guard_slots st v G NZ) as (a & b & Slots & I & J).
assert(Room:signed_cursor_sum st<merge_limit) by(rewrite(signed_cursor_values _ _ _ Slots);unfold merge_limit;lia).
split.
- intros h H;refine(Cost (dec_clock st) res u h _ Map B Nt H);eapply reached_child;[exact Here|eapply while_body_run;eauto;lia].
- destruct res as [exit|];[destruct exit|];try solve[unfold rank;lia|exfalso;exact(no_continue_checked (snd merge_parts) eq_refl _ _ B)].
pose proof(merge_advances (dec_clock st) u a b Slots B) as Step.
assert(Grow:signed_cursor_sum u=signed_cursor_sum st+1).
{ rewrite(signed_cursor_values _ _ _ Slots);destruct Step as [Step|Step];rewrite(signed_cursor_values _ _ _ Step).
- rewrite(signed_index_step a 1 (dimword 64-1) I ltac:(vm_compute;reflexivity));lia.
- rewrite(signed_index_step b 1 (dimword 64-1) J ltac:(vm_compute;reflexivity));lia. }
exists(rank u);split;[unfold rank;lia|].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact NZ|lia|exact B|auto]]|].
exact(conj(mapped_preserved _ _ _ _ B Map) eq_refl).
Qed.
End Qz72d.

Module Qz72e.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2af Qz2 Qz290.
Import Qz72c Qzb3 Qz71c Qz7f Qz81 Qz18 Qzc Qz10 Qz1dc Qzf.
Import Qz72d Qz2a6 Qzc7 Qz80 Qzcb Qz7c.
Definition pass_loop_price g p:=match sort_leaf p with
|Some k=>match g with Cmp Less _ _=>framed_iteration g p k
|_=>Some((statement_steps(While g p)+k)*merge_limit) end
|None=>None end.
Definition merge_pass_quote:=normal_quote_using pass_loop_price bal_fixed (snd left_parts).
Lemma leaf_budget {F} root (start:state 64 F) p n:sort_leaf p=Some n ->reached_budget root start p n.
Proof. intro C;exact(reached_quote_sound root start _ _ (reached_bal_fixed _ _) p n (default_loops _) C). Qed.
Local Opaque bal_fixed sort_leaf.
Lemma copy_signed_row {F} root (start:state 64 F) parts:
(parts=copy_i_parts \/ parts=copy_j_parts) ->
forall e,pass_loop_price(fst parts)(snd parts)=Some e ->
reached_budget root start (sort_loop parts)(statement_steps(sort_loop parts)+e).
Proof.
intros [Ei|Ej] e Q;subst parts;unfold pass_loop_price in Q;
destruct(sort_leaf _) as [n|] eqn:C;[|discriminate| |discriminate].
all:lazymatch type of C with sort_leaf (snd ?parts)=Some ?num => eapply (framed_iteration_price (reached root start) (fst parts)(snd parts) num e) end;[intros;eapply reached_child;eassumption|exact Q|];
exact(leaf_budget root start _ _ C).
Qed.
Lemma merge_signed_row {F} root (start:state 64 F):forall e,pass_loop_price (fst merge_parts)(snd merge_parts)=Some e ->
reached_budget root start (sort_loop merge_parts)(statement_steps(sort_loop merge_parts)+e).
Proof.
intros e Q;unfold pass_loop_price in Q;destruct(sort_leaf(snd merge_parts)) as [n|] eqn:C;[|discriminate].
change(Some((statement_steps(sort_loop merge_parts)+n)*merge_limit)=Some e) in Q;injection Q as <-.
apply merge_loop_work;exact(leaf_budget root start _ _ C).
Qed.
Theorem merge_pass_sound {F} n:merge_pass_quote=Some n ->
@fine_budget F statement_steps (snd left_parts) n.
Proof.
intros Q s r t k M;refine(reached_quote_with_loops (snd left_parts) s _ _ (reached_bal_fixed _ _) _ _ _ Q _ r t k (reached_root _ _) M).
cbn [snd left_parts loop_parts width_parts outer_loops List.nth function_body guestFn_sort_elems body reached_loops List.app].
repeat split;try exact I.
- exact(merge_signed_row (snd left_parts) s).
- exact(copy_signed_row (snd left_parts) s copy_i_parts (or_introl eq_refl)).
- exact(copy_signed_row (snd left_parts) s copy_j_parts (or_intror eq_refl)).
Qed.
Definition merge_pass_price:=21778071765242379273892757087213689503233.
Example merge_pass_checked:merge_pass_quote=Some merge_pass_price.
Proof. vm_compute;reflexivity. Qed.
End Qz72e.

Module Qz72f.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2 Qz290.
Import Qz72c Qzb3 Qz71c Qz7f Qz81 Qz18 Qzc Qz10 Qz1dc Qzf.
Import Qz2af.
Lemma small_signed_lt {F} (s:state 64 F) k1 k2 (x y v:word 64):
has_word s k1 x ->has_word s k2 y ->w2n x<INT_MIN 64 ->w2n y<INT_MIN 64 ->
eval s(Cmp Less (Var Local k1)(Var Local k2))=Some(ValWord v) ->v<>n2w 0 ->w2n x<w2n y.
Proof.
intros X Y S T E Nz;cbn [eval] in E;rewrite X,Y in E;cbn [ValWord word_cmp] in E.
rewrite word_lt_Zs in E;unfold Zs in E;destruct(N.leb_spec (INT_MIN 64)(w2n x));[lia|];
destruct(N.leb_spec (INT_MIN 64)(w2n y));[lia|];destruct(Z.ltb_spec (Z.of_N(w2n x))(Z.of_N(w2n y)));[lia|].
injection E as <-;contradiction.
Qed.
End Qz72f.

Module Qz730.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2 Qz290.
Import Qz72c Qz71c Qz7f Qz81 Qz18 Qzc Qz10 Qz1dc Qzf.
Import Qz2af.
Import Qz2ae Qzb3 Qz72e Qz72f Qzb5 Qzcb Qz107 Qz2a6 Qz80.
Import Qz11.
Definition swap_work:=match sort_leaf swap_tail with Some cost=>cost|None=>0 end.
Example swap_checked:sort_leaf swap_tail=Some swap_work.
Proof. vm_compute;reflexivity. Qed.
End Qz730.

Module Qz731.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2 Qz290.
Import Qz72c Qz71c Qz7f Qz81 Qz18 Qzc Qz10 Qz1dc Qzf.
Import Qz2af.
Import Qz2ae Qzb3 Qz72e Qz72f Qzb5 Qzcb Qz107 Qz2a6 Qz80.
Import Qz11.
Import Qz730 Qz203.
Definition sort_fn:=function_body guestFn_sort_elems.
Definition sort_remainder:=match sort_fn with Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ q))))))=>q|_=>Skip end.
Definition width_tail:=Seq(sort_loop width_parts) sort_remainder.
Definition sort_n_budget {F} p cost:=forall (s:state 64 F) n,mapped s ->has_word s(strlit "n") n ->
w2n n<=4294967296 ->work_at s p cost.
Lemma input_decl {F} key sh e p price:key<>strlit "n" ->@sort_n_budget F p price ->
@sort_n_budget F (Dec key sh e p) ((1+operand_steps e)+price).
Proof.
intros Diff P s n M Nn Size r t k E Nt W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;apply(P (set_var key v s) n M);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Size].
Qed.







Definition sort_small_guard:=match sort_fn with Seq a _=>a|_=>Skip end.
Definition opt_price (o:option N):=match o with Some n=>n|None=>0 end.


Lemma sort_guard_checked:sort_leaf sort_small_guard=Some(opt_price(sort_leaf sort_small_guard)).
Proof. vm_compute;reflexivity. Qed.
End Qz731.

Module Qz732.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz83 Qz38 Qz76.
Import Qz285 Qz284 Qz27d Qz286.
Import Qz1a6.
Import Qz28b Qz1ee.
Import Qz28c Qz1dc.
Import Qz290 Qz81 Qz292 Qz293 Qz723 Qz28e.
Definition full_root_calc u d w:=framed_quote (state_calls u d w) 3 (function_body guestFn_compute_state_root).
Lemma full_root_budget {F} root (start:state 64 F) u d w n:
reached_budget root start (function_body guestFn_mpt_set) u ->
reached_budget root start (function_body guestFn_mpt_root) d ->
reached_budget root start (function_body guestFn_mpt_from_witness) w ->
full_root_calc u d w=Some n ->reached_budget root start (function_body guestFn_compute_state_root) n.
Proof.
intros U D W Q;refine(reached_framed_quote root start (state_calls u d w) 3 _ _ _ Q).
intros f ps p sh n0 Decl;unfold state_calls;destruct(bool_decide(f=strlit "mpt_set")) eqn:S.
{ apply bool_decide_spec in S;subst;intros [= <-];use_decl Decl "mpt_set" guestFn_mpt_set [(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)] One U. }
destruct(bool_decide(f=strlit "mpt_root")) eqn:T.
{ apply bool_decide_spec in T;subst;intros [= <-];use_decl Decl "mpt_root" guestFn_mpt_root [(strlit "m",One);(strlit "out",One)] One D. }
destruct(bool_decide(f=strlit "mpt_from_witness")) eqn:E.
{ apply bool_decide_spec in E;subst;intros [= <-];use_decl Decl "mpt_from_witness" guestFn_mpt_from_witness [(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)] One W. }
intros V;apply everywhere_reached;exact(root_lookup_sound _ _ _ _ _ Decl V).
Qed.



Definition full_root_price:=29006704011031018528665040110193145794765065317987071726534049814805143798427842450804086466637041602.
End Qz732.

Module Qz733.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qz725 Qz720 Qz1ee Qz71f Qz71e.
Definition transaction_calls msg incorporation f:=if bool_decide(f=strlit "process_message_call") then Some msg
else if bool_decide(f=strlit "incorporate_tx_into_block") then Some incorporation
else helper_lookup sender_table hash_precompile_table f.
Definition transaction_cost msg inc:=framed_quote(transaction_calls msg inc) 2 tx_body.
Local Opaque guest_table merge_body tx_body helper_lookup sender_table hash_precompile_table function_body framed_quote.
Theorem transaction_cost_sound {F} root (start:state 64 F) msg inc price:
transaction_cost msg inc=Some price ->
reached_budget root start (function_body guestFn_process_message_call) msg ->
reached_budget root start merge_body inc ->reached_budget root start tx_body price.
Proof.
intros Q Msg Build;apply(reached_framed_quote root start (transaction_calls msg inc) 2);[|exact Q].
assert(Helpers:reached_env root start (helper_lookup sender_table hash_precompile_table)).
{ intros f ps p sh n D P;apply everywhere_reached;exact(tx_helpers_sound _ _ _ _ _ D P). }
set(merge_calls:=fun f=>if bool_decide(f=strlit "incorporate_tx_into_block") then Some inc else helper_lookup sender_table hash_precompile_table f).
assert(Merge:reached_env root start merge_calls).
{ unfold merge_calls;refine(reached_override root start _ (strlit "incorporate_tx_into_block") [] merge_body One _ Helpers _ _).
- vm_compute;reflexivity.
- intros n [= <-];exact Build. }
change(reached_env root start (fun f=>if bool_decide(f=strlit "process_message_call") then Some msg else merge_calls f)).
refine(reached_override root start _ (strlit "process_message_call") [(strlit "msg",One)] (function_body guestFn_process_message_call) One _ Merge _ _).
- vm_compute;reflexivity.
- intros n [= <-];exact Msg.
Qed.
End Qz733.

Module Qz734.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2af Qze7.
Definition normal_finish {F} p (s:state 64 F):=exists t,evaluate(p,s)=(None,t).
Lemma enter_word_decl {F} key e body (s:state 64 F) w:eval s e=Some(ValWord w) ->
normal_finish body (set_var key (ValWord w)s) ->normal_finish (Dec key One e body) s.
Proof.
intros V (u & B);unfold normal_finish;rewrite evaluate_eqn;cbn [evaluate_body];rewrite V.
match goal with |-context[if ?c then _ else _]=>assert(C:c=true) by (apply bool_decide_spec;reflexivity);rewrite C end;unfold set_var in B;rewrite B;eexists;reflexivity.
Qed.
Lemma skip_prefix {F} p q (s:state 64 F):evaluate(p,s)=(None,s) ->normal_finish q s ->normal_finish(Seq p q)s.
Proof. intros A (u & B);exists u;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma zero_while {F} g p (s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(While g p,s)=(None,s).
Proof. intro G;rewrite evaluate_eqn;cbn [evaluate_body];rewrite G;reflexivity. Qed.
Lemma unclamped_zero {F} key (s:state 64 F) n:
has_word s(strlit "n") n ->has_word s key(n2w 0) ->evaluate(clamp_to_n key,s)=(None,s).
Proof.
intros Nn Zero;rewrite evaluate_eqn;cbn [clamp_to_n evaluate_body eval loc];rewrite Nn,Zero;
cbn [ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64)) with 0;replace (w2n n<?0) with false by(symmetry;apply N.ltb_ge;lia).
rewrite evaluate_eqn;reflexivity.
Qed.
Lemma assign_existing {F} k e (s:state 64 F) old w:has_word s k old ->eval s e=Some(ValWord w) ->
normal_finish(Assign Local k e)s.
Proof.
intros L V;unfold normal_finish;rewrite evaluate_eqn;cbn [evaluate_body];rewrite V.
unfold is_valid_value,lookup_kvar;rewrite L;match goal with |-context[if ?c then _ else _]=>assert(C:c=true) by(apply bool_decide_spec;reflexivity);rewrite C end;eexists;reflexivity.
Qed.
Ltac zero_slot:=unfold has_word in *;cbn [locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;first [assumption|reflexivity].
Lemma copy_guard_zero {F} (s:state 64 F) i j:has_word s i (n2w 0) ->has_word s j (n2w 0) ->
eval s(Cmp Less(Var Local i)(Var Local j))=Some(ValWord(n2w 0)).
Proof. intros A B;cbn [eval];rewrite A,B;reflexivity. Qed.
Lemma merge_guard_zero {F} (s:state 64 F):has_word s(strlit "i")(n2w 0) ->has_word s(strlit "mid")(n2w 0) ->
has_word s(strlit "j")(n2w 0) ->has_word s(strlit "right")(n2w 0) ->eval s(fst merge_parts)=Some(ValWord(n2w 0)).
Proof.
intros A B C D;change(fst merge_parts) with (Op And [Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "i")(loc "mid"));Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "j")(loc "right"))]).
cbn [eval loc extra.OPT_MMAP];rewrite A,B,C,D;reflexivity.
Qed.
Lemma zero_sort_left_finishes {F} (s:state 64 F) n:has_word s(strlit "n") n ->
has_word s(strlit "left")(n2w 0) ->has_word s(strlit "width")(n2w 0) ->normal_finish(snd left_parts)s.
Proof.
intros Nn Left Width;rewrite left_row_shape;unfold add_clamped.
Ltac add_zero:=apply(enter_word_decl _ _ _ _ (n2w 0));[cbn [eval extra.OPT_MMAP];unfold has_word in *;
cbn [locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;repeat match goal with H:FLOOKUP _ _=_ |- _=>rewrite H end;reflexivity|].
add_zero;apply skip_prefix;[eapply (unclamped_zero _ _ n);[zero_slot|zero_slot]|].
add_zero;apply skip_prefix;[eapply (unclamped_zero _ _ n);[zero_slot|zero_slot]|].
lazymatch goal with |-normal_finish _ ?st=>change (normal_finish (Dec(strlit "i") One(loc "left")(Dec(strlit "j") One(loc "mid")(Dec(strlit "k") One(loc "left")
(Seq(sort_loop merge_parts)(Seq(sort_loop copy_i_parts)(Seq(sort_loop copy_j_parts)finish_left)))))) st) end.
do 3 (apply(enter_word_decl _ _ _ _ (n2w 0));[cbn [eval loc];zero_slot|]).
apply skip_prefix;[apply zero_while;apply merge_guard_zero;zero_slot|].
do 2 (apply skip_prefix;[apply zero_while;apply copy_guard_zero;zero_slot|]).
apply(assign_existing _ _ _ (n2w 0)(n2w 0));[zero_slot|cbn [eval loc];zero_slot].
Qed.
End Qz734.

Module Qz735.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2af Qze7.
Import Qz734.
Lemma clipped_zero n:clipped n (n2w 0)(n2w 0)=n2w 0.
Proof. unfold clipped;rewrite(proj1 WORD_ADD_0);change(w2n(n2w 0:word 64)) with 0;replace(w2n n<?0) with false by(symmetry;apply N.ltb_ge;lia);reflexivity. Qed.
Lemma zero_guard_value {F} (s:state 64 F) n:
has_word s(strlit "left")(n2w 0) ->has_word s(strlit "n") n ->
eval s(fst left_parts)=Some(ValWord(if (n2w 0<n)%w then n2w 1 else n2w 0)).
Proof.
intros L Nn;change(fst left_parts) with (Cmp Less(loc "left")(loc "n"));cbn [eval loc];rewrite L,Nn;reflexivity.
Qed.
Theorem zero_width_timeout {F} (s:state 64 F) n r t:
has_word s(strlit "left")(n2w 0) ->has_word s(strlit "width")(n2w 0) ->has_word s(strlit "n") n ->
(n2w 0<n)%w=true ->evaluate(sort_loop left_parts,s)=(r,t) ->r=Some TimeOut.
Proof.
remember(clock s) as fuel;revert s r t Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s r t -> L Width Nn Pos E;unfold sort_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(zero_guard_value s n L Nn),Pos in E;change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E.
destruct(clock s=?0) eqn:C;[injection E as <- _;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(zero_sort_left_finishes (dec_clock s) n Nn L Width) as (u & B);rewrite B in E.
pose proof(evaluate_clock _ _ _ _ B) as Fuel;change(clock u<=clock s-1) in Fuel.
apply(IH (clock u) ltac:(lia) u r t eq_refl);try assumption.
- pose proof(sort_left_step (dec_clock s) u _ _ _ L Width Nn B) as Next;rewrite !clipped_zero in Next;exact Next.
- exact(kept_word (strlit "width")(snd left_parts)(dec_clock s) u _ eq_refl B Width).
- exact(kept_word (strlit "n")(snd left_parts)(dec_clock s) u _ eq_refl B Nn).
Qed.
End Qz735.

Module Qz736.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2 Qz290.
Import Qz72c Qz71c Qz7f Qz81 Qz18 Qzc Qz10 Qz1dc Qzf.
Import Qz2af.
Import Qz2ae Qzb3 Qz72e Qz72f Qzb5 Qzcb Qz107 Qz2a6 Qz80.
Import Qz735.
Definition halfword:N:=9223372036854775808.
Definition full_left_inputs {F} (s:state 64 F) n w l:=
has_word s(strlit "n")n /\has_word s(strlit "width")w /\has_word s(strlit "left")l /\
w2n n<halfword /\0<w2n w<=halfword /\w2n l<=w2n n.
Lemma full_left_advances {F} (s t:state 64 F) n w l bit:
full_left_inputs s n w l ->eval s(fst left_parts)=Some(ValWord bit) ->bit<>n2w 0 ->
evaluate(snd left_parts,dec_clock s)=(None,t) ->exists next,full_left_inputs t n w next /\w2n l<w2n next.
Proof.
intros(Nn & W & L & Size & Width & Range) G Nz Run.
assert(Less:w2n l<w2n n) by(apply(small_signed_lt s _ _ l n bit L Nn);try assumption;change(INT_MIN 64) with halfword;lia).
set(mid:=clipped n l w);set(next:=clipped n mid w).
assert(Mid:w2n mid=N.min(w2n n)(w2n l+w2n w)) by(apply clipped_value;unfold halfword in *;lia).
assert(Next:w2n next=N.min(w2n n)(w2n mid+w2n w)) by(apply clipped_value;unfold halfword in *;lia).
exists next;split;[|lia];unfold full_left_inputs;split;[exact(kept_word (strlit "n")(snd left_parts)(dec_clock s)t n eq_refl Run Nn)|].
split;[exact(kept_word (strlit "width")(snd left_parts)(dec_clock s)t w eq_refl Run W)|].
split;[exact(sort_left_step (dec_clock s)t l w n L W Nn Run)|lia].
Qed.
Definition full_left_work:=row_cost left_parts merge_pass_price halfword.
Lemma full_left_pass {F} (s:state 64 F) n w l:mapped s ->full_left_inputs s n w l ->
work_at s (sort_loop left_parts) full_left_work.
Proof.
intros M H r t k E NT W;set(inv:=fun (st:state 64 F) d=>mapped st /\ exists left,full_left_inputs st n w left /\ d=halfword-w2n left).
eapply N.le_trans with (m:=row_cost left_parts merge_pass_price (halfword-w2n l));[|unfold full_left_work,row_cost;nia].
eapply(ranked_fine_work statement_steps (fst left_parts)(snd left_parts) inv merge_pass_price);
[|split;[exact M|exists l;auto]|exact E|exact NT|exact W].
intros st j bit result u (Map & old & Inputs & ->) G NZ Fuel Run Good.
split.
- intros h Grade;exact(merge_pass_sound merge_pass_price merge_pass_checked (dec_clock st) result u h Map Run Good Grade).
- destruct Inputs as (Nn & Wh & L & Size & Width & Range).
assert(Less:w2n old<w2n n) by(eapply small_signed_lt;[exact L|exact Nn|change(INT_MIN 64) with halfword;lia|change(INT_MIN 64) with halfword;lia|exact G|exact NZ]).
destruct result as [exit|];[destruct exit|];try solve[lia].
+ exfalso;assert(Free:continuing_free(snd left_parts)) by(rewrite left_row_shape;unfold add_clamped;repeat first [apply decl_cont_free|apply seq_cont_free|solve[intros F0;apply while_no_continue]|solve[intros F0;apply no_continue_checked;reflexivity]]).
exact(Free F _ _ Run).
+ destruct(full_left_advances st u n w old bit ltac:(repeat first [assumption|split]) G NZ Run) as (next & Inputs & Grow).
exists(halfword-w2n next);split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map)|exists next;auto]].
Qed.
End Qz736.

Module Qz737.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2 Qz290.
Import Qz72c Qz71c Qz7f Qz81 Qz18 Qzc Qz10 Qz1dc Qzf.
Import Qz2af.
Import Qz2ae Qzb3 Qz72e Qz72f Qzb5 Qzcb Qz107 Qz2a6 Qz80.
Import Qz735.
Import Qz736 Qz730 Qz734.
Definition width_word (e:N):word 64:=n2w(2^e).
Lemma width_value e:e<=63 ->0<w2n(width_word e)<=halfword.
Proof.
intro Le;unfold width_word;rewrite w2n_n2w.
assert(B:2^e<=2^63) by(apply N.pow_le_mono_r;lia).
rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;change(2^63) with 9223372036854775808 in B;lia).
split;[apply N.neq_0_lt_0,N.pow_nonzero;discriminate|exact B].
Qed.
Lemma next_width_word e:(width_word e*n2w 2)%w=width_word (N.succ e).
Proof. unfold width_word;rewrite N.pow_succ_r' ,N.mul_comm;apply word_mul_n2w. Qed.
Definition full_width_row:=2+(1+(full_left_work+swap_work)).
Lemma power_width_work {F} (s:state 64 F) n e:mapped s ->
has_word s(strlit "width")(width_word e) ->has_word s(strlit "n")n ->w2n n<halfword ->e<=63 ->
work_at s (snd width_parts) full_width_row.
Proof.
intros M Wh Nn Size Exp;rewrite width_row_shape;intros r t k E NT W;
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E NT W);intros v V u o h;injection V as <-.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
apply(seq_after_work st width_prefix swap_tail full_left_work swap_work).
- apply(full_left_pass st n (width_word e)(n2w 0) M);unfold full_left_inputs,has_word,st;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat first [assumption|reflexivity|apply width_value;assumption|apply N.le_0_l|split].
- intros z Run res fin cost;refine(leaf_budget swap_tail z swap_tail swap_work swap_checked z res fin cost (reached_root _ _) _);exact(mapped_preserved _ st _ _ Run M).
Qed.
Lemma width_guard_value {F} (s:state 64 F) n w:
has_word s(strlit "width")w ->has_word s(strlit "n")n ->eval s(fst width_parts)=Some(ValWord(if (w<n)%w then n2w 1 else n2w 0)).
Proof. intros W Nn;change(fst width_parts) with (Cmp Less(loc "width")(loc "n"));cbn [eval loc];rewrite W,Nn;reflexivity. Qed.
Lemma active_zero_width {F} (s t:state 64 F) n bit r:
has_word s(strlit "width")(n2w 0) ->has_word s(strlit "n")n ->
eval s(fst width_parts)=Some(ValWord bit) ->bit<>n2w 0 ->
evaluate(snd width_parts,s)=(r,t) ->r=Some TimeOut.
Proof.
intros W Nn G Nz E;rewrite(width_guard_value s n _ W Nn) in G;destruct((n2w 0<n)%w) eqn:Pos;[|injection G as <-;contradiction].
rewrite width_row_shape in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
match type of E with context[if ?c then _ else _]=>assert(C:c=true) by(apply bool_decide_spec;reflexivity);rewrite C in E end.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
change(set_locals (locals s |+ (strlit "left",ValWord(n2w 0))) s) with st in E.
destruct(evaluate(Seq width_prefix swap_tail,st)) as [res mid] eqn:Seq;injection E as <- _.
rewrite evaluate_eqn in Seq;cbn [evaluate_body] in Seq;rewrite fix_clock_evaluate in Seq.
destruct(evaluate(width_prefix,st)) as [out fin] eqn:Pass.
assert(Stop:out=Some TimeOut).
{ eapply(zero_width_timeout st n out fin);[| | |exact Pos|exact Pass];
unfold st,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
subst;injection Seq as <- _;reflexivity.
Qed.
End Qz737.

Module Qz738.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2 Qz290.
Import Qz72c Qz71c Qz7f Qz81 Qz18 Qzc Qz10 Qz1dc Qzf.
Import Qz2af.
Import Qz2ae Qzb3 Qz72e Qz72f Qzb5 Qzcb Qz107 Qz2a6 Qz80.
Import Qz735.
Import Qz736 Qz730 Qz734.
Import Qz737 Qz11.
Definition whole_width_loop:=row_cost width_parts full_width_row 65.
Theorem nonnegative_width_loop {F} (s:state 64 F) n e:mapped s ->
has_word s(strlit "n") n ->has_word s(strlit "width")(width_word e) ->w2n n<halfword ->e<=64 ->
work_at s(sort_loop width_parts) whole_width_loop.
Proof.
intros M Nn Wh Size Ex r t k E NT W.
set(inv:=fun (st:state 64 F) d=>mapped st /\ has_word st(strlit "n")n /\
exists exp,exp<=64 /\has_word st(strlit "width")(width_word exp) /\d=65-exp).
eapply N.le_trans with (m:=row_cost width_parts full_width_row (65-e));[|unfold whole_width_loop,row_cost;nia].
eapply(ranked_fine_work statement_steps (fst width_parts)(snd width_parts) inv full_width_row);
[|split;[exact M|split;[exact Nn|exists e;auto]]|exact E|exact NT|exact W].
intros st d bit res u (Map & Nslot & exp & Bound & Width & ->) G Nz Fuel Run Good.
destruct(N.eq_dec exp 64) as [->|Ne].
{ change(width_word 64) with (n2w 0:word 64) in Width.
exfalso;apply Good;exact(active_zero_width (dec_clock st) u n bit res Width Nslot G Nz Run). }
split.
- intros h Grade;exact(power_width_work (dec_clock st)n exp Map Width Nslot Size ltac:(lia) res u h Run Good Grade).
- destruct res as [exit|];[destruct exit|];try solve[lia].
+ exfalso;assert(Free:continuing_free(snd width_parts)) by(rewrite width_row_shape;repeat first [apply decl_cont_free|apply seq_cont_free|solve[intros F0;apply while_no_continue]|solve[intros F0;apply no_continue_checked;reflexivity]]).
exact(Free F _ _ Run).
+ exists(65-N.succ exp);split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map)|]].
split;[exact(kept_word (strlit "n")(snd width_parts)(dec_clock st)u n eq_refl Run Nslot)|].
exists(N.succ exp);split;[lia|split;[rewrite <-next_width_word;exact(sort_width_step (dec_clock st) u (width_word exp) Width Run)|reflexivity]].
Qed.
Lemma large_signed_guard n:halfword<=w2n n ->((n2w 1:word 64)<n)%w=false.
Proof.
intro High;rewrite word_lt_Zs;change(Zs(n2w 1:word 64)) with 1%Z;unfold Zs.
destruct(N.leb_spec (INT_MIN 64)(w2n n)) as [On|Off];[|change(INT_MIN 64) with halfword in Off;lia].
apply Z.ltb_ge;pose proof(w2n_lt n);lia.
Qed.
Theorem initial_width_loop {F} (s:state 64 F) n:mapped s ->has_word s(strlit "n")n ->
has_word s(strlit "width")(n2w 1) ->work_at s(sort_loop width_parts)whole_width_loop.
Proof.
intros M Nn Wh;destruct(N.lt_ge_cases (w2n n) halfword) as [Small|Large].
- exact(nonnegative_width_loop s n 0 M Nn Wh Small ltac:(discriminate)).
- intros r t k E NT W;unfold sort_loop in W;rewrite source_work_unfold in W;cbn [work_layer] in W.
unfold enters_loop in W;rewrite(width_guard_value s n _ Wh Nn),(large_signed_guard n Large) in W.
change(Some(statement_steps(sort_loop width_parts)+0)=Some k) in W;injection W as <-;unfold whole_width_loop,row_cost;lia.
Qed.
End Qz738.

Module Qz739.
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
Import Qz1 Qz25 Qz19 Qz3 Qz5 Qz42 Qz28f Qz7c Qz40 Qz1c Qze7.
Open Scope N_scope.
Import Qz2 Qz290.
Import Qz72c Qz71c Qz7f Qz81 Qz18 Qzc Qz10 Qz1dc Qzf.
Import Qz2af.
Import Qz2ae Qzb3 Qz72e Qz72f Qzb5 Qzcb Qz107 Qz2a6 Qz80.
Import Qz735.
Import Qz736 Qz730 Qz734.
Import Qz737 Qz11.
Import Qz738 Qz731 Qz203.
Lemma width_ready {F} (s:state 64 F):mapped s ->has_word s(strlit "width")(n2w 1) ->
work_at s(sort_loop width_parts) whole_width_loop.
Proof.
intros M Wh;destruct(FLOOKUP(locals s)(strlit "n")) as [v|] eqn:Nn;[destruct v as [a|fs|nm fs];[destruct a as [n];exact(initial_width_loop s n M Nn Wh)| |]|].
all: assert(G:eval s(fst width_parts)=None) by(change(fst width_parts) with (Cmp Less(loc "width")(loc "n"));cbn [eval loc];rewrite Wh,Nn;reflexivity).
all: intros r t k E Nt W;unfold sort_loop in W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W;rewrite G in W;change(Some(statement_steps(sort_loop width_parts)+0)=Some k) in W;injection W as <-;unfold whole_width_loop,row_cost;lia.
Qed.
Definition sort_budget {F} p k:=@fine_budget F statement_steps p k.
Lemma whole_width_start {F}:@sort_budget F (Dec(strlit "width") One(Const(n2w 1)) width_tail)
(2+(1+(whole_width_loop+3825909825659))).
Proof.
intros s r t k M E Nt W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V z o h;injection V as <-;set(st:=set_var(strlit "width")(ValWord(n2w 1))s).
apply(seq_after_work st (sort_loop width_parts) sort_remainder whole_width_loop 3825909825659).
- apply width_ready;[exact M|unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros u Run out fin cost;refine(leaf_budget sort_remainder u sort_remainder 3825909825659 _ u out fin cost (reached_root _ _) _).
+ vm_compute;reflexivity.
+ exact(mapped_preserved _ st _ _ Run M).
Qed.
Lemma whole_decl {F} key sh e p cost:@sort_budget F p cost ->
@sort_budget F (Dec key sh e p)((1+operand_steps e)+cost).
Proof.
intros P s r t k M E Nt W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;exact(P (set_var key v s) o u h M).
Qed.
Lemma whole_bind {F} key sh f args p a b:bal_fixed f=Some a ->@sort_budget F p b ->
@sort_budget F (DecCall key sh f args p)(statement_steps(DecCall key sh f args p)+(a+b)).
Proof.
intros Price P s r t k M;apply(returned_binding_work_at _ _ _ _ _ _ _ s (fun _ _=>True) M).
- intros ps pc rt ls D entry;split;[intros rr tt kk;exact(bal_fixed_sound _ _ _ _ _ D Price entry rr tt kk M)|auto].
- intros u v Map _ rr tt kk;exact(P (set_var key v(set_locals(locals s)u)) rr tt kk Map).
Qed.
Lemma whole_prefix {F} a b k rest:sort_leaf a=Some k ->@sort_budget F b rest ->@sort_budget F (Seq a b)(1+(k+rest)).
Proof.
intros Quote P s r t h M;apply seq_after_work.
- intros rr tt kk;exact(leaf_budget a s a k Quote s rr tt kk (reached_root _ _) M).
- intros u Run rr tt kk;exact(P u rr tt kk (mapped_preserved a s u None Run M)).
Qed.
Definition whole_sort_quote:=normal_quote_using (fun (_:exp 64) (_:prog 64)=>Some((statement_steps(sort_loop width_parts)+full_width_row)*65)) bal_fixed sort_fn.
Definition whole_sort_price:=opt_price whole_sort_quote.
Lemma total_cast {F} p x y:@sort_budget F p x ->x=y ->@sort_budget F p y.
Proof. intros S <-;exact S. Qed.
Theorem whole_sort_sound {F}:@sort_budget F sort_fn whole_sort_price.
Proof.
eapply total_cast.
- unfold sort_fn,function_body;cbn [guestFn_sort_elems body].
eapply whole_prefix;[exact sort_guard_checked|].
eapply whole_bind;[exact (ltac:(vm_compute;reflexivity):bal_fixed(strlit "heap_mark")=Some 2)|].
eapply whole_bind;[exact (ltac:(vm_compute;reflexivity):bal_fixed(strlit "alloc")=Some 84)|].
do 2 eapply whole_decl;exact(@whole_width_start F).
- vm_compute;reflexivity.
Qed.
End Qz739.

Module Qz73a.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import Qz3 Qz5 Qz81 Qz1db Qz195 Qz1ee Qz1d6 Qzc7 Qz80 Qz76 Qzcf Qzb.
Open Scope N_scope.
Definition storage_path:=map strlit ["ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage"].
Definition storage_seed:=depth_table |+ (strlit "decode_witness_to_mpt",public_decoder_work).
Definition storage_table:=fold_left add_counted_call storage_path storage_seed.
Definition storage_price_opt:=normal_lookup storage_table(strlit "idx_start_storage").
Definition shared_index_price:=39574808182400116173612634384024733706045890666462087397481211332285.
Local Opaque guest_table depth_table public_decoder_work.
Lemma storage_path_env {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_env root s (normal_lookup storage_table).
Proof.
intro Paid;unfold storage_table;apply(fold_property add_counted_call (fun m=>reached_env root s(normal_lookup m)) (add_counted_reached root s)).
unfold storage_seed;apply(reached_put root s depth_table (strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (function_body guestFn_decode_witness_to_mpt) One public_decoder_work).
- intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q).
- vm_compute;reflexivity.
- exact Paid.
Qed.
Example shared_index_checked:storage_price_opt=Some shared_index_price.
Proof. vm_compute;reflexivity. Qed.
Lemma shared_index_budget {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_budget root s (function_body guestFn_idx_start_storage) shared_index_price.
Proof.
intro H;refine(storage_path_env root s H (strlit "idx_start_storage") [(strlit "addr",One);(strlit "key",One)] _ (Comb [One;One;One;One]) _ _ shared_index_checked).
vm_compute;reflexivity.
Qed.
End Qz73a.

Module Qz73b.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import Qz3 Qz5 Qz81 Qz1db Qz195 Qz1ee Qz1d6 Qzc7 Qz80 Qz76 Qzcf Qzb.
Open Scope N_scope.
Import Qzc Qz12 Qz73a Qz299 Qz29b Qz71e Qz2a4 Qz1dc Qzb7 Qz18.
Example shared_index_matches:shared_index_price=storage_index_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_lookup function_body storage_index_work builder_table builder_work block_merge_work guest_table incorporation_work.
Lemma witness_builder {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_budget root s (function_body guestFn_update_builder_from_tx) builder_work.
Proof.
intro W;apply(@reached_counted_quote F root s builder_calls 2);[|exact checked_builder_work].
intros f ps p sh n D Q;unfold builder_calls in Q;destruct(decide _) as [->|Diff].
- apply (f_equal (fun x:option N=>match x with Some j=>j|None=>0 end)) in Q;cbn beta iota in Q;subst n.
assert(L:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;rewrite <-shared_index_matches;exact(shared_index_budget root s W).
- apply everywhere_reached;exact(builder_table_sound _ _ _ _ _ D Q).
Qed.
Lemma witness_incorporation {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_budget root s (function_body guestFn_incorporate_tx_into_block) incorporation_work.
Proof.
intro H;apply (@reached_quote_sound F root s (loop_extra_price statement_steps) (incorporation_calls builder_work block_merge_work));[|apply default_loops|exact checked_incorporation_quote].
intros f ps p sh n L Q;unfold incorporation_calls in Q;destruct(decide _) as [->|other].
- injection Q as <-.
assert(D:FLOOKUP guest_table(strlit "update_builder_from_tx")=Some([],(function_body guestFn_update_builder_from_tx,One))) by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;exact(witness_builder root s H).
- destruct(decide _) as [->|];[injection Q as <-|discriminate].
assert(D:FLOOKUP guest_table(strlit "merge_tx_into_block")=Some([],(function_body guestFn_merge_tx_into_block,One))) by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;apply everywhere_reached,block_merge_budget.
Qed.
End Qz73b.

Module Qz73c.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz3e0.
Definition capped_message_price:N:=23893983868788694823764331761306225789522062703017378811469364179338659918696.
End Qz73c.

Module Qz73d.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz1 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz73c.
Definition capped_word_price:N:=13466609398749234128129069342038318287457158846968368070622204846900532091749893852604045863598566883857167.
End Qz73d.

Module Qz73e.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz1 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Definition counted_access_price:=opt_price(bal_quote whole_sort_price).
Example counted_access_checked:bal_quote whole_sort_price=Some counted_access_price.
Proof. vm_compute;reflexivity. Qed.














Local Opaque sorted_bal_price capped_word_price full_root_price counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz73e.

Module Qz73f.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Definition paid_leaf (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=
match nullary_name leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>paid_body p|_=>None end|_=>None end.
Definition paid_opcode (b:word 8):=match dispatch_route (w2w b) dispatcher with Some(_,Some leaf)=>paid_leaf guest_table leaf|_=>None end.
Lemma paid_leaf_lookup tab leaf w:paid_leaf tab leaf=Some w ->
exists f p,leaf=nullary_leaf f /\lookup_code tab f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\paid_body p=Some w.
Proof.
unfold paid_leaf;destruct(nullary_name leaf) as [[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f) as [[args [p sh]]|] eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem paid_returned_event {F} (s t:state 64 F) b w j n:
mapped s ->frame_chain_layout s ->paid_opcode b=Some w ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b j) ->exists m,gas_potential t m /\m+w2n w<=n.
Proof.
intros M Layout Q Pot (pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
unfold paid_opcode in Q;destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(paid_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Op:has_word entry(strlit "op")(w2w b)) by reflexivity.
destruct(dispatch_route_sound _ _ _ R entry Op) as [_ [route _]];rewrite route,Leaf in Run.
destruct(nullary_leaf_returns _ _ entry z rv (proj1 M) L Run) as (v & u & Body & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain s st _ _ _ eq_refl Ch) as (Cs & Before);
destruct(paid_body_sound p w Paid st u ev rec tail v M Cs (Layout _ _ _ Ch) Body) as (Cu & Debit) end.
assert(Eq:memory_globals z=memory_globals u) by(unfold memory_globals;rewrite Mem,G;reflexivity).
destruct(same_memory_chain u t _ _ _ (eq_trans (f_equal (@memory_globals F) End) Eq) Cu) as ((Et & Ct & Next) & After).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz73f.

Module Qz740.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Import Qz4c7 Qz73f Qz3d3 Qz3de Qz2ee Qz3cc.
Lemma nullary_leaf_throws {F} f b (s t:state 64 F) tag val:
lookup_code(code s)f (@nil(panSem.v 64))=Some(b,(FEMPTY,One)) ->
evaluate(nullary_leaf f,s)=(Some(Exception tag val),t) ->
exists u,evaluate(b,set_locals FEMPTY(dec_clock s))=(Some(Exception tag val),u) /\memory_globals t=memory_globals u.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn [nullary_leaf evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _)) in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite L in E;destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[res|] u] eqn:Run;[destruct res|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;discriminate E.
- injection E as -> -> <-;exists u;auto.
Qed.
Lemma paid_dispatch_failure {F} (s t:state 64 F) ev rec tail b w tag err:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "op")(w2w b) ->
paid_opcode b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception tag err),t) ->
failure_bound s t ev rec tail.
Proof.
intros M Ch Place Op Q Pos Run;unfold paid_opcode in Q.
destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(paid_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route,Leaf in Run.
rewrite <-(proj1 M) in L;destruct(nullary_leaf_throws _ _ _ _ _ _ L Run) as (u & Body & Same).
set(en:=set_locals FEMPTY(dec_clock s)) in Body.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & W).
destruct(paid_throw_sound p w Paid Pos en u ev rec tail tag err M Ce Place Body) as (Cu & Debit).
destruct(failure_same u t ev rec tail Same Cu) as (Ct & End).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;split;[exact Ct|lia].
Qed.
Theorem caught_paid_debit {F} (s t:state 64 F) b w n:
mapped s ->empty_word s ->frame_chain_layout s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
paid_opcode b=Some w ->0<w2n w ->gas_potential s n ->failed_frame_call (dec_clock s)t b ->
exists m,gas_potential t m /\m<n.
Proof.
intros M Em Layout Ready Q Pos Pot (pc & u & z & exn & Run & Handler & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & Initial).
destruct(paid_dispatch_failure en z ev rec tail b w _ exn M Ce Layout eq_refl Q Pos Run) as (Cz & Debit).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in Handler end.
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Run (M:mapped en)).
assert(Emz:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") (Em:empty_word en) Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn) by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn (proj1 Mz) Err Handler) as (err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught)) in Body.
destruct(same_memory_chain z inner _ _ _ eq_refl Cz) as (Ci & Eq).
destruct(handler_preserves_placed_chain inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body) as (Cf & Pay).
change(runnable_bit inner ev rec) with (runnable_bit z ev rec) in Pay.
destruct(same_memory_chain fin t _ _ _ (f_equal (@memory_globals F)(eq_trans End Out)) Cf) as ((Et & Ct & Next) & Final).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz740.

Module Qz741.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Import Qz4c7 Qz73f Qz3d3 Qz3de Qz2ee Qz3cc.
Import Qzc Qz1b9 Qz740 Qz3d0 Qz2ed Qz3d2 Qz3ce Qz3c2.
Import SourceSemantics.
Definition positive_quote b:=match paid_opcode b with Some w=>0 <? w2n w|None=>false end.
Definition needs_transition_proof e:=match e with frame_cleanup _=>True|opcode_failed b _ _|opcode_returned b _=>positive_quote b=false end /\unpriced_spill_case e.
End Qz741.

Module Qz742.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz4ee Qz2c0 Qz18e.
Import Qz4ed Qz4ef Qzde.
Definition push_call_post {F} (s t:state 64 F) ev rec tail (r:option(result 64)):Prop:=
match r with
|None=>current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->memory_globals t=memory_globals s
|_=>True end.
Theorem push_word_call_effect {F} (s t:state 64 F) ev rec tail es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push_word")es,s)=(r,t) ->push_call_post s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP guest_table(strlit "stack_push_word")=Some([(strlit "w",One)],(function_body guestFn_stack_push_word,One))) by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn [evaluate_body] in Outer;destruct(extra.OPT_MMAP _ _) as [vs|];[|injection Outer as <- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_ && _)%bool in Outer;[|injection Outer as <- <-;exact I].
destruct(clock s=?0) in Outer;[injection Outer as <- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st) in Outer end.
rewrite(evaluate_eqn(function_body guestFn_stack_push_word)) in Outer;cbn [function_body guestFn_stack_push_word body evaluate_body] in Outer;rewrite fix_clock_evaluate in Outer.
destruct(same_memory_chain s x ev rec tail eq_refl Ch) as (Cx & W).
lazymatch type of Outer with context[evaluate(Call _ _ ?args,x)]=>destruct(evaluate(Call(Some(None,None))(strlit "stack_push")args,x)) as [[out|] u] eqn:Push;
pose proof(placed_push_effect x u ev rec tail args _ M Cx Place (same_memory_operands s x _ _ _ eq_refl Layout) Push) as Eff end.
- destruct out;try solve[injection Outer as <- <-;exact I].
+ exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(frame_statement_exit p eq_refl _ _ _ Push) end.
+ injection Outer as <- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _)) in Outer;cbn [evaluate_body eval] in Outer;destruct(_<=?_) in Outer;[|injection Outer as <- <-;exact I].
destruct(negb _) in Outer;[injection Outer as <- <-;exact I|];injection Outer as <- <-;destruct Eff as (Cu & Bound).
split;[exact(proj1(same_memory_chain u (set_locals(locals s)(empty_locals u)) ev rec tail eq_refl Cu))|change(chain_weight u ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail));lia].
Qed.
End Qz742.

Module Qz743.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz4ee Qz2c0 Qz18e.
Import Qz4ed Qz4ef Qzde.
Import Qz742.
Definition choose_push cond lhs rhs:prog 64:=If cond (Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs).
Lemma choose_push_effect {F} (s t:state 64 F) ev rec tail cond lhs rhs r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(choose_push cond lhs rhs,s)=(r,t) ->push_call_post s t ev rec tail r.
Proof.
intros M Ch P Lay R;rewrite evaluate_eqn in R;cbn [choose_push evaluate_body] in R.
destruct(eval s cond) as [[[w]| | ]|];try solve[injection R as <- <-;exact I].
destruct(negb _) in R;[exact(placed_push_effect s t ev rec tail lhs r M Ch P Lay R)|exact(placed_push_effect s t ev rec tail rhs r M Ch P Lay R)].
Qed.
Theorem push_bool_call_effect {F} (s t:state 64 F) ev rec tail es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push_bool")es,s)=(r,t) ->push_call_post s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP guest_table(strlit "stack_push_bool")=Some([(strlit "b",One)],(function_body guestFn_stack_push_bool,One))) by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn [evaluate_body] in Outer;destruct(extra.OPT_MMAP _ _) as [vs|];[|injection Outer as <- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_ && _)%bool in Outer;[|injection Outer as <- <-;exact I].
destruct(clock s=?0) in Outer;[injection Outer as <- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st) in Outer end.
rewrite(evaluate_eqn(function_body guestFn_stack_push_bool)) in Outer;cbn [function_body guestFn_stack_push_bool body evaluate_body] in Outer;rewrite fix_clock_evaluate in Outer.
destruct(same_memory_chain s x ev rec tail eq_refl Ch) as (Cx & W).
lazymatch type of Outer with context[evaluate(If ?g (Call _ _ ?lhs) (Call _ _ ?rhs),x)]=>destruct(evaluate(choose_push g lhs rhs,x)) as [[out|] u] eqn:Push;
change(evaluate(choose_push g lhs rhs,x)) with (evaluate(If g (Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs),x)) in Push;
rewrite Push in Outer;pose proof(choose_push_effect x u ev rec tail g lhs rhs _ M Cx Place (same_memory_operands s x _ _ _ eq_refl Layout) Push) as Eff end.
- destruct out;try solve[injection Outer as <- <-;exact I].
+ exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(falls_through_sound p eq_refl _ _ _ Push) end.
+ injection Outer as <- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _)) in Outer;cbn [evaluate_body eval] in Outer;destruct(_<=?_) in Outer;[|injection Outer as <- <-;exact I].
destruct(negb _) in Outer;[injection Outer as <- <-;exact I|];injection Outer as <- <-;destruct Eff as (Cu & Bound).
split;[exact(proj1(same_memory_chain u (set_locals(locals s)(empty_locals u)) ev rec tail eq_refl Cu))|change(chain_weight u ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail));lia].
Qed.
End Qz743.

Module Qz744.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz2c0 Qz18e.
Import Qz743 Qz4ee Qz4ed Qz742 Qz4ef.
Definition push_and_finish f args q:=Seq (Call(Some(None,None)) f args) q:prog 64.
Definition single_push (p:prog 64):option {v:mlstring*(list(exp 64)*prog 64) | p=push_and_finish(fst v)(fst(snd v))(snd(snd v))}:=
match p as z return option {v | z=push_and_finish(fst v)(fst(snd v))(snd(snd v))} with
|Seq(Call(Some(None,None)) f args)q=>Some(exist _ (f,(args,q)) eq_refl)
|_=>None end.
Definition is_push f:=(bool_decide(f=strlit "stack_push") ||(bool_decide(f=strlit "stack_push_word") ||bool_decide(f=strlit "stack_push_bool")))%bool.
Definition checked_push_suffix p:=match single_push p with
|Some(exist _ (f,(_,q)) _)=>is_push f && cap_check pc_calls [] common_slots q|None=>false end.
Definition observed_push_exit (r:option(result 64)):=match r with
|Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Lemma checked_push_suffix_sound {F} p (s t:state 64 F) ev rec tail r:
checked_push_suffix p=true ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
operand_layout s ev rec tail ->evaluate(p,s)=(r,t) ->observed_push_exit r ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
unfold checked_push_suffix;destruct(single_push p) as [[[f [args q]] Eq]|];[|discriminate].
intros OK M Ch Place Layout Run Seen;apply Bool.andb_true_iff in OK as [PushOK Finish].
rewrite Eq in Run;rewrite evaluate_eqn in Run;cbn [push_and_finish evaluate_body fst snd] in Run;rewrite fix_clock_evaluate in Run.
set(c:=Call(Some(None,None)) f args:prog 64) in *;destruct(evaluate(c,s)) as [[out|] u] eqn:P.
- injection Run as <- <-;destruct out;cbn [observed_push_exit] in Seen;try contradiction.
+ exfalso;exact(frame_statement_exit c eq_refl _ _ _ P).
+ assert(Same:memory_globals u=memory_globals s).
{ unfold is_push in PushOK;apply Bool.orb_true_iff in PushOK as [A|A];[|apply Bool.orb_true_iff in A as [A|A]];apply bool_decide_spec in A;subst f.
- exact(placed_push_effect s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(push_word_call_effect s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(push_bool_call_effect s u ev rec tail args _ M Ch Place Layout P Seen). }
destruct(same_memory_chain _ _ _ _ _ Same Ch);split;[assumption|lia].
- assert(Bound:current_chain u ev rec tail /\chain_weight u ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)).
{ unfold is_push in PushOK;apply Bool.orb_true_iff in PushOK as [A|A];[|apply Bool.orb_true_iff in A as [A|A]];apply bool_decide_spec in A;subst f.
- exact(placed_push_effect s u ev rec tail args _ M Ch Place Layout P).
- exact(push_word_call_effect s u ev rec tail args _ M Ch Place Layout P).
- exact(push_bool_call_effect s u ev rec tail args _ M Ch Place Layout P). }
exact(cap_check_sound ev rec tail _ pc_calls common_slots Place common_unmetered (pc_calls_sound _ _ _ _ Place)
q [] Finish u t r (mapped_preserved _ _ _ _ P M) (fun k In=>False_rect _ In) Bound Run).
Qed.
End Qz744.

Module Qz745.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz2c0 Qz18e.
Import Qz4ee Qz4ed Qz742 Qz4ef.
Import Qz744 Qz4f5.
Fixpoint computed_push_suffix (p:prog 64):bool:=match p with
|Dec _ _ _ q=>computed_push_suffix q
|DecCall _ _ f _ q=>arithmetic_reader 5 f && computed_push_suffix q
|_=>checked_push_suffix p end.
Lemma computed_push_sound {F} p:computed_push_suffix p=true ->forall (s t:state 64 F) ev rec tail r,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(r,t) ->observed_push_exit r ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
induction p;cbn [computed_push_suffix];try solve[intros; eapply checked_push_suffix_sound;eassumption].
- intros Q st t ev rec tail r M Ch Place Layout E Seen;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-.
lazymatch type of B with evaluate(_,?x)=_=>destruct(same_memory_chain st x _ _ _ eq_refl Ch) as (Cx & Before);
destruct(IHp Q x u ev rec tail _ M Cx Place (same_memory_operands st x _ _ _ eq_refl Layout) B Seen) as (Cu & Bound) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as [Ct Eq];split;[exact Ct|lia] end.
- intros Q st t ev rec tail r M Ch Place Layout E Seen;apply Bool.andb_true_iff in Q as [Read Next].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:B.
assert(Mem:memory_globals u=memory_globals st) by(exact(arithmetic_reader_sound 5 _ Read _ _ _ _ L _ _ o (proj1 M:code(set_locals ls(dec_clock st))=guest_table) B)).
destruct(same_memory_chain st u _ _ _ Mem Ch) as (Cu & Before).
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;contradiction].
+ destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?x)=_=>destruct(same_memory_chain u x _ _ _ eq_refl Cu) as (Cx & Enter);
destruct(IHp Next x y ev rec tail _ (mapped_preserved _ _ _ _ B M:mapped x) Cx Place (same_memory_operands st x _ _ _ Mem Layout) Y Seen) as (Cy & Bound) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain y last _ _ _ eq_refl Cy) as (Ct & Eq);split;[exact Ct|lia] end.
+ injection E as <- <-;lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as (Ct & Eq);split;[exact Ct|lia] end.
Qed.
End Qz745.

Module Qz746.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4.
Import Qz2c0 Qz18e.
Import Qz745 Qz744 Qz4ef Qz4ee Qz4c5 Qz4c7.
Definition push_opcode_charge p:=match first_debit p with
|Some(exist _ (w,q) _)=>if computed_push_suffix q then Some w else None|None=>None end.
Lemma paid_push_finish {F} q w (s paid t:state 64 F) ev rec tail rv r:
computed_push_suffix q=true ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(function_body guestFn_charge_gas,set_locals (FEMPTY |+ (strlit "amount",ValWord w))(dec_clock s))=(Some(panSem.Return rv),paid) ->
evaluate(q,set_locals(locals s)paid)=(r,t) ->observed_push_exit r ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
intros Q M Ch Place Layout Pay Rest Seen.
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & Before).
destruct(charge_placed_chain entry paid ev rec tail w rv M Ce Place eq_refl Pay) as (Cp & Debit).
pose proof(charge_preserves_operands entry paid ev rec tail rv (proj1 Ce) (same_memory_operands s entry _ _ _ eq_refl Layout) Pay) as Lp.
set(x:=set_locals(locals s)paid) in *.
destruct(same_memory_chain paid x _ _ _ eq_refl Cp) as (Cx & Wx).
destruct(computed_push_sound q Q x t ev rec tail r (mapped_preserved _ _ _ _ Pay M:mapped x) Cx Place (same_memory_operands paid x _ _ _ eq_refl Lp) Rest Seen) as (Ct & Bound);split;[exact Ct|lia].
Qed.
Theorem push_opcode_returns {F} p w (s t:state 64 F) ev rec tail ret:
push_opcode_charge p=Some w ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
unfold push_opcode_charge;destruct(first_debit p) as [[[amount q] Eq]|];[|discriminate].
destruct(computed_push_suffix q) eqn:Q;[|discriminate];intros [= ->] M Ch Place Layout R;rewrite Eq in R.
destruct(literal_call_then_return _ _ _ _ _ q s t ret (proj1 M) (literal_charge_lookup w) R) as (v & paid & Pay & Rest).
exact(paid_push_finish q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest I).
Qed.
Theorem push_opcode_fails {F} p w (s t:state 64 F) ev rec tail err:
push_opcode_charge p=Some w ->0<w2n w ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->failure_bound s t ev rec tail.
Proof.
unfold push_opcode_charge;destruct(first_debit p) as [[[amount q] Eq]|];[|discriminate].
destruct(computed_push_suffix q) eqn:Q;[|discriminate];intros [= ->] Pos M Ch Place Layout R;rewrite Eq in R.
assert(L:=literal_charge_lookup w);rewrite <-(proj1 M) in L.
destruct(exceptional_literal_prefix _ _ _ _ _ _ s t _ err L R) as [(u & Failed & End)|(v & paid & Pay & Rest)].
- lazymatch type of Failed with evaluate(_,?st)=_=>exact(failure_same s t _ _ _ (eq_trans End (charge_exception_unchanged st u _ err (proj1 M) Failed)) Ch) end.
- destruct(paid_push_finish q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest eq_refl) as (Ct & Bound).
assert(B:runnable_bit s ev rec<=1) by(unfold runnable_bit;destruct(_ && _)%bool;lia);split;[exact Ct|lia].
Qed.
End Qz746.

Module Qz747.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz4ee Qz2c0 Qz18e.
Import Qz4ef.
Lemma returning_pop_nonempty {F} (s t:state 64 F) sp ret:
eval s(gas_load(strlit "ev")16)=Some(ValWord sp) ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->0<w2n sp.
Proof.
intros Stack Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & fin & Read & Body & _).
change(eval s(gas_load(strlit "ev")16)=Some v) in Read;rewrite Stack in Read;injection Read as <-.
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as (Guard & _).
destruct(N.eq_dec(w2n sp)0) as [Zero|Pos];[|lia];apply lemmas.w2n_eq_0 in Zero;subst sp.
change (Some(ValWord(n2w 1))=Some(ValWord(n2w 0):panSem.v 64)) in Guard;discriminate Guard.
Qed.
Theorem pop_preserves_operands {F} (s t:state 64 F) ev rec tail v:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return v),t) ->operand_layout t ev rec tail.
Proof.
intros M Ch Place (base & sp & cap & Region & B & S & C & Height & Range & Arena) Run.
assert(D:memaddrs s(ev+n2w 16)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
pose proof(frame_slot_read _ ev 16 sp (proj1 Ch) D S) as Read.
pose proof(returning_pop_nonempty s t sp v Read Run) as Pos.
destruct(stack_pop_frame s t ev sp v (proj1 Ch) Read Run) as (Gl & New & Other).
exists base,(sp-n2w 1)%w,cap;split;[exact Region|split;[|split;[exact New|split]]].
- unfold gas_cell;rewrite Other;[exact B|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- unfold gas_cell;rewrite Other;[exact C|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);change(w2n sp-1<=w2n cap);lia|split;[exact Range|]].
unfold child_arena in *;rewrite Gl;exact Arena.
Qed.
End Qz747.

Module Qz748.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz4b6 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4.
Import Qz4ee Qz2c0 Qz18e.

Import Qz746 Qz744 Qz747 Qz4ef Qz4c5 Qz4c6 Qz4c7.
Fixpoint pop_push_charge p:=match p with
|DecCall _ _ f [] q=>if bool_decide(f=strlit "stack_pop") then pop_push_charge q else None
|Seq _ _=>push_opcode_charge p|_=>None end.
Theorem pop_push_returns {F} p w:pop_push_charge p=Some w ->forall(s t:state 64 F) ev rec tail ret,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Layout Run;try discriminate Q.
- exact(push_opcode_returns _ _ _ _ _ _ _ _ Q M Ch Place Layout Run).
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then pop_push_charge p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & v & z & u & _ & L & Pop & End & ->).
rewrite(proj1 M) in L;rewrite(lookup_body _ _ _ _ _ _ _ _ stack_lookup L) in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & Initial);
destruct(returned_pop_chain st z ev rec tail _ M Cs Place Pop) as (Cz & After);
pose proof(pop_preserves_operands st z ev rec tail _ M Cs Place (same_memory_operands start st _ _ _ eq_refl Layout) Pop) as Lz end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(same_memory_chain z st _ _ _ eq_refl Cz) as (Ce & Enter);
destruct(IHp Q st u ev rec tail _ (mapped_preserved _ _ _ _ Pop M) Ce Place (same_memory_operands z st _ _ _ eq_refl Lz) End) as (Cu & Paid) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as (Cf & Final);split;[exact Cf|lia] end.
Qed.
Theorem pop_push_fails {F} p w:pop_push_charge p=Some w ->0<w2n w ->forall(s t:state 64 F) ev rec tail err,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->failure_bound s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail err M Ch Place Layout Run;try discriminate Q.
- exact(push_opcode_fails _ _ _ _ _ _ _ _ Q Pos M Ch Place Layout Run).
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then pop_push_charge p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(function_body guestFn_stack_pop,(FEMPTY,pop_decl))).
{ unfold lookup_code;rewrite(proj1 M),stack_lookup;match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(exceptional_binding _ _ _ [] _ _ _ _ start fin [] (strlit "EvmErr") err eq_refl L Run) as [(u & Bad & End)|(v & u & z & Pop & Body & End)].
+ lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(pop_exception_memory st u (strlit "EvmErr") err (proj1 M) Bad) as Same end.
exact(failure_same start fin ev rec tail (eq_trans End Same) Ch).
+ lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & W);
destruct(returned_pop_chain st u ev rec tail v M Cs Place Pop) as (Cu & EqW);
pose proof(pop_keeps_runnable st u ev rec tail v M Cs Place Pop) as Bit;
pose proof(pop_preserves_operands st u ev rec tail v M Cs Place (same_memory_operands start st _ _ _ eq_refl Layout) Pop) as Lu;
change(runnable_bit st ev rec) with (runnable_bit start ev rec) in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain u st _ _ _ eq_refl Cu) as (Ce & Enter);
destruct(IHp Q Pos st z ev rec tail err (mapped_preserved _ _ _ _ Pop M) Ce Place (same_memory_operands u st _ _ _ eq_refl Lu) Body) as (Cz & Paid);
change(runnable_bit st ev rec) with (runnable_bit u ev rec) in Paid end.
destruct(failure_same z fin ev rec tail End Cz) as (Cf & Final).
split;[exact Cf|lia].
Qed.
End Qz748.

Module Qz749.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Import Qz748 Qz746 Qz744 Qz4ef Qz4ee.
Definition active_operands {F} (s:state 64 F):=forall ev rec tail,current_chain s ev rec tail ->operand_layout s ev rec tail.
Definition push_leaf (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=
match nullary_name leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>pop_push_charge p|_=>None end|_=>None end.
Definition reflected_push_opcode (b:word 8):=match dispatch_route (w2w b) dispatcher with Some(_,Some leaf)=>push_leaf guest_table leaf|_=>None end.
Lemma push_leaf_lookup tab leaf w:push_leaf tab leaf=Some w ->
exists f p,leaf=nullary_leaf f /\lookup_code tab f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\pop_push_charge p=Some w.
Proof.
unfold push_leaf;destruct(nullary_name leaf) as [[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f) as [[args [p sh]]|] eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem push_returned_event {F} (s t:state 64 F) b w j n:
mapped s ->frame_chain_layout s ->active_operands s ->reflected_push_opcode b=Some w ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b j) ->exists m,gas_potential t m /\m+w2n w<=n.
Proof.
intros M Layout Operands Q Pot (pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
unfold reflected_push_opcode in Q;destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(push_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Op:has_word entry(strlit "op")(w2w b)) by reflexivity.
destruct(dispatch_route_sound _ _ _ R entry Op) as [_ [route _]];rewrite route,Leaf in Run.
destruct(nullary_leaf_returns _ _ entry z rv (proj1 M) L Run) as (v & u & Body & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain s st _ _ _ eq_refl Ch) as (Cs & Before);
destruct(pop_push_returns p w Paid st u ev rec tail v M Cs (Layout _ _ _ Ch) (same_memory_operands s st _ _ _ eq_refl (Operands _ _ _ Ch)) Body) as (Cu & Debit) end.
assert(Eq:memory_globals z=memory_globals u) by(unfold memory_globals;rewrite Mem,G;reflexivity).
destruct(same_memory_chain u t _ _ _ (eq_trans (f_equal (@memory_globals F) End) Eq) Cu) as ((Et & Ct & Next) & After).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.

Import Qz740 Qz3cc Qz4c7 Qz3de Qz3d3.
Lemma push_dispatch_failure {F} (s t:state 64 F) ev rec tail b w err:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->has_word s(strlit "op")(w2w b) ->
reflected_push_opcode b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr") err),t) ->
failure_bound s t ev rec tail.
Proof.
intros M Ch Place Operands Op Q Pos Run;unfold reflected_push_opcode in Q.
destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(push_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route,Leaf in Run.
rewrite <-(proj1 M) in L;destruct(nullary_leaf_throws _ _ _ _ _ _ L Run) as (u & Body & Same).
set(en:=set_locals FEMPTY(dec_clock s)) in Body.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & W).
destruct(pop_push_fails p w Paid Pos en u ev rec tail err M Ce Place (same_memory_operands s en _ _ _ eq_refl Operands) Body) as (Cu & Debit).
destruct(failure_same u t ev rec tail Same Cu) as (Ct & End).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;split;[exact Ct|lia].
Qed.
Theorem caught_push_debit {F} (s t:state 64 F) b w n:
mapped s ->empty_word s ->frame_chain_layout s ->active_operands s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
reflected_push_opcode b=Some w ->0<w2n w ->gas_potential s n ->failed_frame_call (dec_clock s)t b ->
exists m,gas_potential t m /\m<n.
Proof.
intros M Em Layout Operands Ready Q Pos Pot (pc & u & z & exn & Run & Handler & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & Initial).
destruct(push_dispatch_failure en z ev rec tail b w exn M Ce Layout (same_memory_operands s en _ _ _ eq_refl (Operands _ _ _ Ch)) eq_refl Q Pos Run) as (Cz & Debit).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in Handler end.
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Run (M:mapped en)).
assert(Emz:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") (Em:empty_word en) Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn) by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn (proj1 Mz) Err Handler) as (err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught)) in Body.
destruct(same_memory_chain z inner _ _ _ eq_refl Cz) as (Ci & Eq).
destruct(handler_preserves_placed_chain inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body) as (Cf & Pay).
change(runnable_bit inner ev rec) with (runnable_bit z ev rec) in Pay.
destruct(same_memory_chain fin t _ _ _ (f_equal (@memory_globals F)(eq_trans End Out)) Cf) as ((Et & Ct & Next) & Final).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz749.

Module Qz74a.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Import Qz4c7 Qz73f Qz3d3 Qz3de Qz2ee Qz3cc.
Import Qzc Qz1b9 Qz740 Qz3d0 Qz2ed Qz3d2 Qz3ce Qz3c2.
Import SourceSemantics.
Import Qz741 Qz749.
Definition push_positive b:=match reflected_push_opcode b with Some w=>0 <? w2n w|None=>false end.
Definition push_event e:=match e with opcode_failed b _ _|opcode_returned b _=>push_positive b|_=>false end.
End Qz74a.

Module Qz74b.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f6 Qz4f4 Qz4f2 Qz4b6 Qz744 Qz4ef.
Lemma above_heap_operands {F} (s t:state 64 F) ev rec tail:
globals t=globals s ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail) /\operand_layout t ev rec tail.
Proof.
intros G W Ch Place Layout.
pose proof(parent_cells_above ev rec tail (w2n rec) Place (N.le_refl _)) as Cells.
destruct Ch as (Ev & Cur & Chain);split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|].
- exact(transport_spill_chain s t ev rec _ _ Chain (fun f I=>proj2(Cells f I)) W).
- split;[exact(total_footprint s t _ _ Cells W)|apply(operand_layout_transport s t _ _ _ G);[|exact Layout]].
pose proof(proj1(placed_basic _ _ _ Place)) as Room;destruct Place as (_ & Low & _);intros i In;unfold gas_cell;apply W;destruct In as [<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
Qed.
Theorem immediate_suffix_returned {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(immediate_suffix,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(immediate_buffer_allocated s t hp n ret M Hp Cap N Run) as (x & last & Mx & Mem & G & Mk & Tmp & Len & Fit & R & End).
destruct(immediate_buffer_return x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) R) as (u & z & Mu & Gu & Outside & Push & Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a) by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(above_heap_operands s u ev rec tail Globals Keep Ch Place Layout) as (Cu & Eq & Lu).
destruct(checked_push_suffix_sound immediate_push_end u z ev rec tail _ ltac:(vm_compute;reflexivity) Mu Cu Place Lu Push I) as (Cz & Bound).
destruct(same_memory_chain z t _ _ _ (eq_trans End Last) Cz) as (Ct & Final);split;[exact Ct|lia].
Qed.
End Qz74b.

Module Qz74c.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f6 Qz4f4 Qz4f2 Qz4b6 Qz744 Qz4ef.
Import Qz74b.
Theorem immediate_push_returned {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(function_body guestFn_op_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n(immediate_price n)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(immediate_charge_selected s n N) in Run.
destruct(literal_call_then_return _ _ _ _ _ _ s t ret (proj1 M) (literal_charge_lookup(immediate_price n)) Run) as (v & paid & Pay & Tail).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st) in Pay end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & W).
destruct(charge_placed_chain entry paid ev rec tail _ v M Ce Place eq_refl Pay) as (Cp & Debit).
pose proof(charge_preserves_operands entry paid _ _ _ _ (proj1 Ce)(same_memory_operands s entry _ _ _ eq_refl Lay) Pay) as Lp.
destruct(charge_gas_frame entry paid ev v (proj1 Ce) Pay) as (G & _).
set(x:=set_locals(locals s)paid) in Tail.
destruct(same_memory_chain paid x _ _ _ eq_refl Cp) as (Cx & Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(immediate_suffix_returned x t ev rec tail hp n ret (mapped_preserved _ _ _ _ Pay M) Cx Place
(same_memory_operands paid x _ _ _ eq_refl Lp) Hx Cap Low N Size Tail) as (Ct & Bound);split;[exact Ct|lia].
Qed.
End Qz74c.

Module Qz74d.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f6 Qz4f4 Qz4f2 Qz4b6 Qz744 Qz4ef.
Import Qz74b.
Import Qz74c.
Definition push_argument (b:N):exp 64 :=
if b=?95 then Const(n2w 0) else Op Sub [Var Local(strlit "op");Const(n2w 95)].
Definition push_leaf b:prog 64 :=
Seq(panLang.Call(Some(None,None))(strlit "op_push")[push_argument b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=
match dispatch_route(n2w b) dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition push_bytes:=List.map N.of_nat (List.seq 95 33).
Example reflected_push_routes:
List.map routed_leaf push_bytes=List.map(fun b=>Some(push_leaf b))push_bytes.
Proof. vm_compute;reflexivity. Qed.
Lemma map_agree_inside {A B} (f g:A->B) xs x:
List.map f xs=List.map g xs ->List.In x xs ->f x=g x.
Proof. induction xs as [|y ys IH];cbn;[tauto|];intros Eq [<-|In];injection Eq as H T;[exact H|exact(IH T In)]. Qed.
Lemma push_byte_route b:95<=b<=127 ->routed_leaf b=Some(push_leaf b).
Proof.
intros Range;apply(map_agree_inside _ _ _ _ reflected_push_routes).
unfold push_bytes;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma push_argument_value {F} (s:state 64 F) b:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->eval s(push_argument b)=Some(ValWord(n2w(b-95))).
Proof.
intros Range O;unfold push_argument;destruct(b=?95) eqn:E.
- apply N.eqb_eq in E;subst;reflexivity.
- cbn [eval extra.OPT_MMAP];rewrite O. change (Some(@ValWord 64 (n2w b-n2w 95)%w)=Some(ValWord(n2w(b-95)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 95:word 64)%w)push_bytes=List.map(fun i:N=>w2n(n2w(i-95):word 64))push_bytes) by(vm_compute;reflexivity).
assert(In:List.In b push_bytes) by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(map_agree_inside _ _ _ _ Table In).
Qed.
End Qz74d.

Module Qz74e.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f6 Qz4f4 Qz4f2 Qz4b6 Qz744 Qz4ef.
Import Qz74b.
Import Qz74c Qz74d.
Definition push_locals (n:word 64):=FEMPTY |+ (strlit "nbytes",ValWord n).
Lemma push_code_lookup n:
lookup_code guest_table(strlit "op_push")[ValWord n]=Some(function_body guestFn_op_push,(push_locals n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP guest_table(strlit "op_push")=Some([(strlit "nbytes",One)],(function_body guestFn_op_push,One))) by(vm_compute;reflexivity).
rewrite L;match goal with |- context [bool_decide ?P]=>assert(B:bool_decide P=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma push_leaf_returns {F} b (s t:state 64 F) rv:
95<=b<=127 ->code s=guest_table ->has_word s(strlit "op")(n2w b) ->
evaluate(push_leaf b,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(function_body guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(panSem.Return v),u) /\memory_globals t=memory_globals u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _)) in Run;cbn [evaluate_body extra.OPT_MMAP] in Run.
rewrite(push_argument_value s b Range O),C in Run;cbn [option.OPTION_BIND] in Run;rewrite push_code_lookup in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(function_body guestFn_op_push,_)) as [[r|] u] eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _) in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;[injection Run as _ <-|discriminate Run].
repeat eexists.
Qed.
Theorem push_dispatch_returned {F} b (s t:state 64 F) ev rec tail hp rv:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n(immediate_price(n2w(b-95)))<=chain_weight s ((ev,rec)::tail).
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(push_byte_route b Range) as L.
unfold routed_leaf in L;destruct(dispatch_route _ _) as [[cost [leaf|]]|] eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O) as [_ [Path _]];rewrite Path in Run.
destruct(push_leaf_returns b s t rv Range (proj1 M) O Run) as (v & u & Call & End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & We).
assert(N:has_word entry(strlit "nbytes")(n2w(b-95))) by(unfold has_word,entry,push_locals;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32) by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(immediate_push_returned entry u ev rec tail hp _ v M Ce Place (same_memory_operands s entry _ _ _ eq_refl Lay) Hp Cap Low N Size Call) as (Cu & D).
destruct(same_memory_chain u t _ _ _ End Cu) as (Ct & Wt);split;[exact Ct|lia].
Qed.
End Qz74e.

Module Qz74f.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f6 Qz4f4 Qz4f2 Qz4b6 Qz744 Qz4ef.
Import Qz74b.
Import Parameters.
Import Qz74e Qz63.
Lemma operand_heap_bounds {F} (s:state 64 F) ev rec tail:guest_arenas s ->operand_layout s ev rec tail ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n heap_limit /\w2n heap_limit<=w2n rec.
Proof.
intros (hp & fp & sp & (Hp & Fp & Sp) & Base & Cap & Low & Frame & Scratch & Align)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & fp' & sp' & Fp' & Sp' & Bound).
rewrite Fp in Fp';injection Fp' as <-;exists hp;split;[exact Hp|change(w2n hp<=scratchStart /\scratchStart<=w2n rec);lia].
Qed.
Theorem installed_push_dispatch_returned {F} b (s t:state 64 F) ev rec tail rv:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->guest_arenas s ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n(immediate_price(n2w(b-95)))<=chain_weight s ((ev,rec)::tail).
Proof.
intros Byte Op M Ch Place Layout Arenas Run;destruct(operand_heap_bounds s ev rec tail Arenas Layout) as (hp & Hp & Cap & Low).
exact(push_dispatch_returned b s t ev rec tail hp rv Byte Op M Ch Place Layout Hp Cap Low Run).
Qed.
End Qz74f.

Module Qz750.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f6 Qz4f4 Qz4f2 Qz4b6 Qz744 Qz4ef.
Import Qz74b.
Import Parameters.
Import Qz74e Qz63.
Import Qz74f Qz74d.
Definition push_byte_price (b:N):N:=if b=?95 then 2 else 3.
Lemma push_byte_price_checked b:95<=b<=127 ->w2n(immediate_price(n2w(b-95)))=push_byte_price b.
Proof.
intros Range.
assert(Table:List.map(fun i=>w2n(immediate_price(n2w(i-95))))push_bytes=List.map push_byte_price push_bytes) by(vm_compute;reflexivity).
apply(map_agree_inside _ _ _ _ Table);apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Theorem returning_push_debit_bytes {F} b (s t:state 64 F) ev rec tail rv:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->guest_arenas s ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+push_byte_price b<=chain_weight s ((ev,rec)::tail).
Proof.
intros Range O M Ch Place Layout Arenas Run;rewrite <-(push_byte_price_checked b Range).
exact(installed_push_dispatch_returned b s t ev rec tail rv Range O M Ch Place Layout Arenas Run).
Qed.
End Qz750.

Module Qz751.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Import Qz748 Qz746 Qz744 Qz4ef Qz4ee.
Import Qz749 Qz750 Qz63.
Theorem immediate_returned_event {F} (s t:state 64 F) b j n:
mapped s ->frame_chain_layout s ->active_operands s ->guest_arenas s ->95<=w2n b<=127 ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b j) ->exists m,gas_potential t m /\m+push_byte_price(w2n b)<=n.
Proof.
intros M Layout Operands Arenas Range Pot (pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & Before).
assert(Op:has_word entry(strlit "op")(n2w(w2n b))) by reflexivity.
destruct(returning_push_debit_bytes (w2n b) entry z ev rec tail rv Range Op M Ce (Layout _ _ _ Ch)
(same_memory_operands s entry _ _ _ eq_refl (Operands _ _ _ Ch)) Arenas Run) as (Cz & Pay).
destruct(same_memory_chain z t _ _ _ (f_equal (@memory_globals F) End) Cz) as ((Et & Ct & Next) & After).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz751.

Module Qz752.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Import Qz4c7 Qz73f Qz3d3 Qz3de Qz2ee Qz3cc.
Import Qzc Qz1b9 Qz740 Qz3d0 Qz2ed Qz3d2 Qz3ce Qz3c2.
Import SourceSemantics.
Import Qz741 Qz749.
Import Qz74a Qz751 Qz750 Qz63.
Definition immediate_byte (b:word 8):bool:=(95<=?w2n b) && (w2n b<=?127).






Lemma immediate_byte_range b:immediate_byte b=true ->95<=w2n b<=127.
Proof. unfold immediate_byte;rewrite Bool.andb_true_iff,!N.leb_le;auto. Qed.
End Qz752.

Module Qz753.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz5 Qz3 Qz48d Qz49.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz4c2 Qz4bd Qz4e.
Fixpoint excludes_evm_call (depth:nat) (f:funname):bool:=
match depth with O=>false|S d=>
match FLOOKUP guest_table f with Some(_,(p,_))=>avoids_exception(strlit "EvmErr")(excludes_evm_call d)p
|None=>false end end.
Lemma excludes_evm_call_sound {F} depth f (vs:list(panSem.v 64)) b ls rt:
excludes_evm_call depth f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
@excludes_tag(strlit "EvmErr") F b.
Proof.
revert F f vs b ls rt;induction depth as [|d IH];intros F f vs b ls rt A L;[discriminate A|].
cbn [excludes_evm_call] in A;unfold lookup_code in L;
destruct(FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Lookup;[|discriminate A];
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
apply(avoids_exception_sound _ (excludes_evm_call d));[intros; eapply IH;eassumption|exact A].
Qed.
Definition push_helpers:=map strlit ["heap_mark";"alloc";"buffer_read";"u256_from_be";"heap_release"].
Example reflected_push_helpers:List.forallb(excludes_evm_call 5)push_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Theorem push_helper_excludes_evm {F} f (vs:list(panSem.v 64)) b ls rt:List.In f push_helpers ->
lookup_code guest_table f vs=Some(b,(ls,rt)) ->@excludes_tag(strlit "EvmErr") F b.
Proof.
intros In L;apply(excludes_evm_call_sound 5 f vs b ls rt);[exact(proj1(List.forallb_forall _ _) reflected_push_helpers f In)|exact L].
Qed.
End Qz753.

Module Qz754.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz40 Qz67 Qz5 Qz753 Qz4c2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma push_helper_bind_exception {F} name sh f es p (s t:state 64 F) err:
List.In f push_helpers ->code s=guest_table ->
evaluate(DecCall name sh f es p,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val(set_locals(locals s)z))=(Some(Exception(strlit "EvmErr")err),u) /\t=leave_local s u name.
Proof.
intros In C;rewrite evaluate_eqn;cbn [evaluate_body].
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate 1.
- destruct(_ && _)%bool;[|discriminate];destruct(evaluate(p,_)) as [r u] eqn:U.
intros [= -> <-];exists vs,b,ls,rt,v,z,u;exact(conj eq_refl(conj Look(conj B(conj U eq_refl)))).
- intros [= -> -> <-];rewrite C in Look;exfalso;exact(push_helper_excludes_evm f vs b ls rt In Look (set_locals ls(dec_clock s)) z err C B).
Qed.
Lemma push_helper_seq_exception {F} f es p (s t:state 64 F) err:
List.In f push_helpers ->code s=guest_table ->
evaluate(Seq(Call(Some(None,None))f es)p,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists u,evaluate(Call(Some(None,None))f es,s)=(None,u) /\evaluate(p,u)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros In C;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Call _ _ _,s)) as [[r|] u] eqn:R.
- intros [= -> <-];exfalso;refine(@avoids_exception_sound (strlit "EvmErr")(fun g=>bool_decide(g=f)) _ F (Call(Some(None,None))f es) _ s u err C R).
+ intros G g vs b ls rt A L;apply bool_decide_spec in A;subst;exact(push_helper_excludes_evm _ _ _ _ _ In L).
+ cbn [avoids_exception];apply bool_decide_spec;reflexivity.
- intros Run;exists u;auto.
Qed.
End Qz754.

Module Qz755.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f6 Qz4f4 Qz4f2 Qz4b6 Qz744 Qz4ef.
Import Qz74b.
Import Qz754 Qz753 Qz4f3 Qz4f5.
Lemma immediate_alloc_exception {F} (s t:state 64 F) hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")n ->
evaluate(immediate_suffix,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists (x last:state 64 F),mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")n /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(Some(Exception(strlit "EvmErr")ret),last) /\memory_globals t=memory_globals last.
Proof.
intros M Hp Hcap N E;destruct(push_helper_bind_exception _ _ (strlit "heap_mark") _ _ _ _ _ ltac:(cbn;tauto) (proj1 M) E) as (vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One))) by(rewrite(proj1 M);exact heap_mark_entry).
pose proof(mark_keeps_memory s u _ _ _ _ _ _ Fn L Mark) as Mu.
destruct(mark_binding_return _ _ _ _ _ s u _ _ Fn Hp L Mark) as (Gu & Cu & ->).
destruct(push_helper_bind_exception _ _ (strlit "alloc") _ _ (set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u)) _ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M)) Rest) as (vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code u) in Look;rewrite Cu,(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in Alloc end.
destruct(heap_alloc_return entry mid (n2w 32) v (eq_trans Cu(proj1 M)) eq_refl Alloc) as (p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p)) in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid) by(exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))));rewrite Gm;change(globals entry) with (globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _ (Fits Hcap) Top)].
Qed.

Lemma immediate_buffer_exception {F} (s t:state 64 F) dst n mark ret:
mapped s ->has_word s(strlit "tmp")dst ->has_word s(strlit "nbytes")n ->has_word s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(immediate_buffer,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists (x z:state 64 F),mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\unchanged_around_bytes s x (w2n dst)(w2n n) /\
evaluate(immediate_push_end,x)=(Some(Exception(strlit "EvmErr")ret),z) /\memory_globals t=memory_globals z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in immediate_buffer with Seq ?p ?q=>destruct(push_helper_seq_exception (strlit "buffer_read") _ q s t ret ltac:(cbn;tauto) (proj1 M) Run) as (u & Read & Body) end.
lazymatch type of Read with evaluate(Call _ _ [?a;?b;?c;?d;?e],_)=_=>destruct(buffer_call_range s u a b c d e n dst (proj1 M) N D ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Read) as (Lu & Gu & W) end.
assert(Code:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(push_helper_bind_exception _ _ (strlit "u256_from_be") _ _ _ _ _ ltac:(cbn;tauto) Code Body) as (vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5 (strlit "u256_from_be")=true) by(vm_compute;reflexivity).
pose proof(arithmetic_reader_sound 5 _ Ok _ _ _ _ Look (set_locals ls(dec_clock u)) y _ Cu Decode) as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st) in Rest;destruct(push_helper_seq_exception (strlit "heap_release") _ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu) Rest) as (x & Release & Tail) end.
assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu)).
assert(Me:has_word entry(strlit "mark")mark) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(release_mark_effect entry x mark Ce Me Release) as (_ & Mx & Gx).
exists x,z;split;[exact(mapped_preserved _ _ _ _ Release (mapped_preserved _ _ _ _ Decode (mapped_preserved _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry) with (globals y);change(globals y=globals u) in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.

Theorem immediate_suffix_exception {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(immediate_suffix,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(immediate_alloc_exception s t hp n ret M Hp Cap N Run) as (x & last & Mx & Mem & G & Mk & Tmp & Len & Fit & R & End).
destruct(immediate_buffer_exception x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) R) as (u & z & Mu & Gu & Outside & Push & Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a) by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(above_heap_operands s u ev rec tail Globals Keep Ch Place Layout) as (Cu & Eq & Lu).
destruct(checked_push_suffix_sound immediate_push_end u z ev rec tail _ ltac:(vm_compute;reflexivity) Mu Cu Place Lu Push eq_refl) as (Cz & Bound).
destruct(same_memory_chain z t _ _ _ (eq_trans End Last) Cz) as (Ct & Final);split;[exact Ct|lia].
Qed.
End Qz755.

Module Qz756.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f6 Qz4f4 Qz4f2 Qz4b6 Qz744 Qz4ef.
Import Qz74b.
Import Qz755 Qz4c5 Qz4c6.
Theorem immediate_push_exception {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(function_body guestFn_op_push,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
failure_bound s t ev rec tail.
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(immediate_charge_selected s n N) in Run.
assert(L:=literal_charge_lookup(immediate_price n));rewrite <-(proj1 M) in L.
destruct(exceptional_literal_prefix _ _ _ _ _ _ s t (strlit "EvmErr") ret L Run) as [(u & Failed & End)|(v & paid & Pay & Tail)].
{ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(charge_exception_unchanged st u _ ret (proj1 M) Failed) as Same end.
exact(failure_same s t ev rec tail (eq_trans End Same) Ch). }
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st) in Pay end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & W).
destruct(charge_placed_chain entry paid ev rec tail _ v M Ce Place eq_refl Pay) as (Cp & Debit).
pose proof(charge_preserves_operands entry paid _ _ _ _ (proj1 Ce)(same_memory_operands s entry _ _ _ eq_refl Lay) Pay) as Lp.
destruct(charge_gas_frame entry paid ev v (proj1 Ce) Pay) as (G & _).
set(x:=set_locals(locals s)paid) in Tail.
destruct(same_memory_chain paid x _ _ _ eq_refl Cp) as (Cx & Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(immediate_suffix_exception x t ev rec tail hp n ret (mapped_preserved _ _ _ _ Pay M) Cx Place
(same_memory_operands paid x _ _ _ eq_refl Lp) Hx Cap Low N Size Tail) as (Ct & Bound).
assert(Bit:runnable_bit s ev rec<=1) by(unfold runnable_bit;destruct(_ && _)%bool;lia).
assert(Pos:0<w2n(immediate_price n)) by(unfold immediate_price;destruct(bool_decide _);[change(0<2)|change(0<3)];lia).
split;[exact Ct|lia].
Qed.
End Qz756.

Module Qz757.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1 Qz3be.
Import Qz4b5 Qz190 Qz47a Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b7 Qz4b8.
Import Qz4b9.
Import Qz156 Qz16a Qz86 Qz1c Qz9d Qz50 Qz4ad.
Import Qz4ba Qz4e Qz40.
Import Qz4bb Qz4bc.
Import Qz4bd Qzf0.
Import Qz4c1 Qz4c4 Qz4c7.
Import Qz18e.
Import Qz4ee.
Import Qz4f0 Qz197 Qz4f Qz2c0.
Import Qz4f6 Qz4f4 Qz4f2 Qz4b6 Qz744 Qz4ef.
Import Qz74b.
Import Qz74c Qz74d.
Import Qz756 Qz74e.
Lemma push_leaf_exception {F} b (s t:state 64 F) rv:
95<=b<=127 ->code s=guest_table ->has_word s(strlit "op")(n2w b) ->
evaluate(push_leaf b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->
exists u,evaluate(function_body guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\memory_globals t=memory_globals u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _)) in Run;cbn [evaluate_body extra.OPT_MMAP] in Run.
rewrite(push_argument_value s b Range O),C in Run;cbn [option.OPTION_BIND] in Run;rewrite push_code_lookup in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(function_body guestFn_op_push,_)) as [[r|] u] eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _) in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
Theorem push_dispatch_exception {F} b (s t:state 64 F) ev rec tail hp rv:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")rv),t) ->
failure_bound s t ev rec tail.
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(push_byte_route b Range) as L.
unfold routed_leaf in L;destruct(dispatch_route _ _) as [[cost [leaf|]]|] eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O) as [_ [Path _]];rewrite Path in Run.
destruct(push_leaf_exception b s t rv Range (proj1 M) O Run) as (u & Call & End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & We).
assert(N:has_word entry(strlit "nbytes")(n2w(b-95))) by(unfold has_word,entry,push_locals;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32) by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(immediate_push_exception entry u ev rec tail hp _ rv M Ce Place (same_memory_operands s entry _ _ _ eq_refl Lay) Hp Cap Low N Size Call) as (Cu & D).
destruct(failure_same u t _ _ _ End Cu) as (Ct & Wt);change(runnable_bit entry ev rec) with (runnable_bit s ev rec) in D;split;[exact Ct|lia].
Qed.
End Qz757.

Module Qz758.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qz3d2 Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Import Qz748 Qz746 Qz744 Qz4ef Qz4ee.
Import Qz749 Qz757 Qz74f Qz63 Qz740 Qz3cc Qz4c7 Qz3de Qz3d3.
Theorem caught_immediate_debit {F} (s t:state 64 F) b n:
mapped s ->empty_word s ->frame_chain_layout s ->active_operands s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
guest_arenas s ->95<=w2n b<=127 ->gas_potential s n ->failed_frame_call (dec_clock s)t b ->
exists m,gas_potential t m /\m<n.
Proof.
intros M Em Layout Operands Ready Arenas Range Pot (pc & u & z & exn & Run & Handler & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & Initial).
destruct(operand_heap_bounds s ev rec tail Arenas (Operands _ _ _ Ch)) as (hp & Hp & Cap & Low).
destruct(push_dispatch_exception (w2n b) en z ev rec tail hp exn Range eq_refl M Ce Layout (same_memory_operands s en _ _ _ eq_refl (Operands _ _ _ Ch)) Hp Cap Low Run) as (Cz & Debit).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in Handler end.
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Run (M:mapped en)).
assert(Emz:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") (Em:empty_word en) Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn) by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn (proj1 Mz) Err Handler) as (err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught)) in Body.
destruct(same_memory_chain z inner _ _ _ eq_refl Cz) as (Ci & Eq).
destruct(handler_preserves_placed_chain inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body) as (Cf & Pay).
change(runnable_bit inner ev rec) with (runnable_bit z ev rec) in Pay.
destruct(same_memory_chain fin t _ _ _ (f_equal (@memory_globals F)(eq_trans End Out)) Cf) as ((Et & Ct & Next) & Final).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qz758.

Module Qz759.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Import Qz4c7 Qz73f Qz3d3 Qz3de Qz2ee Qz3cc.
Import Qzc Qz1b9 Qz740 Qz3d0 Qz2ed Qz3d2 Qz3ce Qz3c2.
Import SourceSemantics.
Import Qz741 Qz749.
Import Qz74a Qz752 Qz751 Qz750 Qz758.
Definition immediate_event e:=match e with opcode_returned b _|opcode_failed b _ _=>immediate_byte b|_=>false end.
End Qz759.

Module Qz75a.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz76 Qz1d6 Qz81 Qzb7 Qz1ee Qzc7 Qz3 Qz5 Qz2b1 Qz2d8 Qz723 Qz2d6.
Open Scope N_scope.
Definition insertion_wrapper_table insertion:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",insertion) |+ (strlit "_mpt_delete_node_body",packed_delete_cost)
|+ (strlit "_node_rlp_fill",bounded_fill_cost)).
Local Opaque trie_ops_table packed_delete_cost bounded_fill_cost.


Local Transparent trie_ops_table packed_delete_cost bounded_fill_cost.
End Qz75a.

Module Qz75b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Local Opaque evaluate.
Definition write_parent_link:=If (Cmp asm.Equal (Var Local(strlit "slot"))(Const(n2w 0)))
(Assign Local(strlit "result")(Var Local(strlit "r")))
(Store(Var Local(strlit "slot"))(Var Local(strlit "r"))):prog 64.
Definition rotate_cursor:=Seq(Assign Local(strlit "node")(Var Local(strlit "next_node")))
(Seq(Assign Local(strlit "slot")(Var Local(strlit "next_slot")))final_level_copy).
Example insertion_tail_shape:insert_tail=Seq write_parent_link rotate_cursor.
Proof. reflexivity. Qed.
Lemma parent_link_write {F} (s t:state 64 F) slot r:
has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->
evaluate(write_parent_link,s)=(None,t) ->
forall a,memory t a=if bool_decide(slot<>n2w 0 /\a=slot) then panSem.Word r else memory s a.
Proof.
intros S R E;unfold write_parent_link in E;pose proof(branch_guard s _ slot (n2w 0) S) as G.
destruct(bool_decide(slot=n2w 0)) eqn:Test.
- apply bool_decide_spec in Test;subst slot;rewrite(take_true _ _ _ _ G) in E.
rewrite(assign_from_word _ _ _ _ _ R E);intro a;destruct(bool_decide _) eqn:A;[apply bool_decide_spec in A;tauto|reflexivity].
- assert(N:slot<>n2w 0) by(intro U;subst;discriminate Test).
rewrite(take_false _ _ _ _ G) in E.
destruct(stored_word s t (Var Local(strlit "slot"))(Var Local(strlit "r")) slot r S R E) as (_ & Hit & Rest);intro a;destruct(bool_decide(slot<>n2w 0 /\ a=slot)) eqn:A.
+ apply bool_decide_spec in A;destruct A as [_ ->];exact Hit.
+ apply Rest;intro Eq;assert(T:bool_decide(slot<>n2w 0 /\ a=slot)=true) by(apply bool_decide_spec;auto);congruence.
Qed.
Lemma rotate_memory {F} (s t:state 64 F):evaluate(rotate_cursor,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail);destruct(sequence_normal _ _ _ _ Tail) as (v & B & C).
unfold final_level_copy in C;repeat match goal with
|H:evaluate(Assign Local _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn [evaluate_body] in H;
destruct(eval _ _) in H;[|discriminate H];destruct(is_valid_value _ _ _ _) in H;[injection H as <-|discriminate H]
end;reflexivity.
Qed.
Theorem insertion_tail_heap {F} (s t:state 64 F) slot r:
has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->
evaluate(insert_tail,s)=(None,t) ->
forall a,memory t a=if bool_decide(slot<>n2w 0 /\ a=slot) then panSem.Word r else memory s a.
Proof.
intros S R E;rewrite insertion_tail_shape in E;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
rewrite(rotate_memory _ _ B);exact(parent_link_write s u slot r S R A).
Qed.
End Qz75b.

Module Qz75c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Definition child_setup addr delta:prog 64:=
Seq(Assign Local(strlit "r")(Var Local(strlit "node")))
(Seq(Assign Local(strlit "next_node")(panLang.Load One addr))
(Seq(Assign Local(strlit "next_slot")addr)(advance_by delta))).
Definition child_address branch:exp 64:=if branch:bool then
Op Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]
else Op Add[Var Local(strlit "node");panLang.Const(n2w 48)].
Example checked_child_setups:
extension_matched=child_setup(child_address false)(Var Local(strlit "pl")) /\
branch_descends=child_setup(child_address true)(panLang.Const(n2w 1)).
Proof. split;reflexivity. Qed.
Lemma read_child_pointer {F} (s:state 64 F) addr v:
eval s(panLang.Load One addr)=Some v ->
exists p w,eval s addr=Some(ValWord p) /\memory s p=panSem.Word w /\v=ValWord w.
Proof.
cbn [eval];destruct(eval s addr) as [[[p]| |]|] eqn:A;
destruct(is_wf_shape _ _) eqn:Sh;try discriminate.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[|discriminate].
destruct(memory s p) as [w] eqn:M;intros [= <-];exists p,w;auto.
Qed.
Lemma assigned_value {F} (s t:state 64 F) key e:
evaluate(Assign Local key e,s)=(None,t) ->exists v,eval s e=Some v /\t=set_var key v s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e) as [v|];[|discriminate];destruct(is_valid_value _ _ _ _);[intros [= <-];eauto|discriminate].
Qed.
Lemma child_address_frame {F} (s:state 64 F) branch v:
eval(set_var(strlit "next_node")v s)(child_address branch)=eval s(child_address branch).
Proof. destruct branch;cbn [child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Definition next_child_link {F} (s:state 64 F):=exists slot child,
has_word s(strlit "next_slot")slot /\has_word s(strlit "next_node")child /\memory s slot=panSem.Word child.
Theorem child_setup_link {F} branch delta (s t:state 64 F) node:
has_word s(strlit "node")node ->evaluate(child_setup(child_address branch)delta,s)=(None,t) ->
memory t=memory s /\has_word t(strlit "r")node /\next_child_link t.
Proof.
intros Node E;destruct(sequence_normal _ _ _ _ E) as (u & Save & Body).
destruct(sequence_normal _ _ _ _ Body) as (v & Fetch & Tail).
destruct(sequence_normal _ _ _ _ Tail) as (z & Slot & Advance).
destruct(sequence_normal _ _ _ _ Advance) as (y & Level & Go).
destruct(assigned_value _ _ _ _ Go) as (gv & _ & ->);destruct(assigned_value _ _ _ _ Level) as (lv & _ & ->).
destruct(assigned_value _ _ _ _ Slot) as (sv & Address & ->).
destruct(assigned_value _ _ _ _ Fetch) as (cv & Read & ->).
destruct(read_child_pointer _ _ _ Read) as (p & w & At & M & ->).
rewrite child_address_frame,At in Address;injection Address as <-.
rewrite(assign_from_word _ _ _ _ _ Node Save) in *.
split;[reflexivity|];split.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists p,w;unfold has_word;cbn [set_var set_locals locals memory];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz75c.

Module Qz75d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c.
Definition cursor_link {F} (s:state 64 F):=exists slot node,has_word s(strlit "slot")slot /\
has_word s(strlit "node")node /\(slot<>n2w 0 ->memory s slot=panSem.Word node).
Lemma rotate_child {F} (s t:state 64 F) slot child:
has_word s(strlit "next_slot")slot ->has_word s(strlit "next_node")child ->
evaluate(rotate_cursor,s)=(None,t) ->has_word t(strlit "slot")slot /\has_word t(strlit "node")child.
Proof.
intros S N E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail).
destruct(sequence_normal _ _ _ _ Tail) as (v & B & C).
destruct(assigned_value _ _ _ _ C) as (lv & _ & ->).
rewrite(assign_from_word _ _ _ _ _ N A) in *.
assert(Su:has_word (set_var(strlit "node")(ValWord child)s)(strlit "next_slot")slot) by
(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
rewrite(assign_from_word _ _ _ _ _ Su B).
unfold has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz75d.

Module Qz75e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Definition descent_effect {F} (s t:state 64 F) node:=
inactive(strlit "go")t \/ (memory t=memory s /\has_word t(strlit "r")node /\next_child_link t).
Definition descent_arm {F} p:=forall (s t:state 64 F) node, code s=guest_table ->
has_word s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->descent_effect s t node.
Definition descent_temp k:=k<>strlit "node" /\k<>strlit "go" /\k<>strlit "r" /\k<>strlit "next_slot" /\k<>strlit "next_node".
Lemma descent_arm_off {F} p:framed(strlit "go")p=true ->@descent_arm F p.
Proof.
intros Q s t node _ _ Off E;left;unfold inactive,has_word in *;rewrite(framed_sound _ _ Q s t None E I);exact Off.
Qed.
Lemma descent_arm_if {F} g a b:@descent_arm F a ->@descent_arm F b ->@descent_arm F (If g a b).
Proof.
intros A B s t node C N Off E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[eapply A|eapply B];eassumption.
Qed.
Lemma descent_scope {F} k v (s z u:state 64 F) node:descent_temp k ->
memory z=memory s ->descent_effect(set_var k v(set_locals(locals s)z))u node ->descent_effect s(leave_local s u k)node.
Proof.
intros (_ & G & R & P & W) M [Off|(Heap & Saved & p & w & Ps & Ws & Cell)].
- left;eapply leave_word;[exact G|exact Off].
- right;split;[exact(eq_trans Heap M)|split;[exact(leave_word _ _ _ _ _ R Saved)|]].
exists p,w;split;[exact(leave_word _ _ _ _ _ P Ps)|split;[exact(leave_word _ _ _ _ _ W Ws)|exact Cell]].
Qed.
Lemma scoped_arm {F} k v p (s z u:state 64 F) node:
descent_temp k ->@descent_arm F p ->code z=guest_table ->memory z=memory s ->
has_word s(strlit "node")node ->inactive(strlit "go")s ->
evaluate(p,set_var k v(set_locals(locals s)z))=(None,u) ->descent_effect s (leave_local s u k) node.
Proof.
intros T P C M N Off E;apply(descent_scope k v s z u node T M);apply(P (set_var k v(set_locals(locals s)z)) u node C);[| |exact E];
destruct T as (D & G & _);unfold inactive,has_word in *;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma descent_arm_dec {F} k sh e p:descent_temp k ->@descent_arm F p ->@descent_arm F (Dec k sh e p).
Proof.
intros T B s t node C N Off E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
apply(scoped_arm k v p s s u node T B C eq_refl N Off);destruct s;exact Run.
Qed.
Lemma descent_arm_read {F} k sh f args p:descent_temp k ->erase_read_env f=true ->@descent_arm F p ->
@descent_arm F (DecCall k sh f args p).
Proof.
intros T Read B s t node C N Off E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & _ & L & Run & Body & ->).
rewrite C in L;pose proof(erase_reads_sound _ Read vs pc ls rt L (set_locals ls(dec_clock s)) z _ C Run) as M.
apply(scoped_arm k v p s z u node T B (eq_trans(evaluate_code_invariant _ _ _ _ Run) C) (f_equal fst M) N Off Body).
Qed.
Theorem active_child_arms {F}:@descent_arm F insert_extension /\@descent_arm F insert_branch.
Proof.
split.
all:repeat first [solve[apply descent_arm_off;reflexivity]|apply descent_arm_if|apply descent_arm_dec;[repeat split;discriminate|]|
apply descent_arm_read;[repeat split;discriminate|vm_compute;reflexivity|]|
solve[intros s t node C N Off E;right;exact(child_setup_link false (Var Local(strlit "pl")) s t node N E)]|
solve[intros s t node C N Off E;right;exact(child_setup_link true (panLang.Const(n2w 1)) s t node N E)]].
Qed.
End Qz75e.

Module Qz75f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Import Qz2d0 Qz2ce Qz1c Qz65 Qz4a.
Local Opaque evaluate guest_table.
Import Qz2d1 Qz51 Qzf.
Import Qz2d2 Qz68 Qz50 Qz93.
Import Qz5ec.
Definition cache_cell (node a:word 64):Prop:=
a=(node+n2w 8)%w \/ a=(node+n2w 16)%w \/ a=(node+n2w 24)%w.
Lemma cache_store_value {F} (s t:state 64 F) node i:
has_word s(strlit "nd")node ->
evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->
forall a,memory t a=if bool_decide(a=(node+n2w i)%w) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Nd E;destruct(stored_word s t _ (panLang.Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ _ Nd) eq_refl E) as (_ & Hit & Miss).
intro a;destruct(bool_decide(a=(node+n2w i)%w)) eqn:K;[apply bool_decide_spec in K;subst;exact Hit|].
apply Miss;intro Eq;subst a;assert(B:bool_decide((node+n2w i)%w=(node+n2w i)%w)=true) by(apply bool_decide_spec;reflexivity);congruence.
Qed.
Theorem invalidate_cache_value {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->evaluate(invalidate_site,s)=(None,t) ->
forall a,memory t a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Code Node E;destruct(ordinary_call_exit _ _ _ _ _ E I) as (vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Nd:has_word entry(strlit "nd")node) by(unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (y & B & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & C & End).
destruct(invalidate_store entry x node 8 Nd A) as (Nx & M1).
destruct(invalidate_store x y node 16 Nx B) as (Ny & M2).
destruct(invalidate_store y z node 24 Ny C) as (_ & M3).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate].
intro a;change(memory z a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a);rewrite(cache_store_value y z node 24 Ny C a),(cache_store_value x y node 16 Nx B a),(cache_store_value entry x node 8 Nd A a).
unfold cache_cell;repeat match goal with |-context[if bool_decide ?P then _ else _]=>destruct(bool_decide P) eqn:? end;
try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;
repeat match goal with H:bool_decide ?P=false|-_=>assert(~P) by(intro V;apply (proj2(bool_decide_spec _)) in V;congruence);clear H end;tauto.
Qed.
End Qz75f.

Module Qz760.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Definition choice_cache_effect {F} (s t:state 64 F) node:=inactive(strlit "go")t \/
((forall a,memory t a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a) /\
has_word t(strlit "r")node /\next_child_link t).
Theorem active_choice_cache {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->inactive(strlit "go")s ->
evaluate(insert_choice,s)=(None,t) ->choice_cache_effect s t node.
Proof.
intros Code N Off E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
pose proof(branch_guard s _ node (n2w 0) N) as Guard;destruct(bool_decide(node=n2w 0)) eqn:Null.
- rewrite(take_true _ _ _ _ Guard) in E;left;unfold inactive,has_word in *;
lazymatch type of E with evaluate(?cmd,s)=_=>rewrite(framed_sound (strlit "go") cmd eq_refl s t None E I) end;exact Off.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as (val & fin & _ & Run & ->).
set(entry:=set_var(strlit "k")val s) in *;destruct(sequence_normal _ _ _ _ Run) as (u & Check & Tail).
pose proof(mpt_fail_guard _ _ entry u Code Check) as ->;destruct(sequence_normal _ _ _ _ Tail) as (z & Inval & Choose).
assert(En:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(invalidate_footprint entry z node Code En Inval) as [Loc _].
assert(Nz:has_word z(strlit "node")node) by(unfold has_word;rewrite Loc;exact En).
assert(Offz:inactive(strlit "go")z) by(unfold inactive,has_word;rewrite Loc;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Arm:descent_effect z fin node).
{ lazymatch type of Choose with evaluate(?cmd,z)=_=>assert(B:@descent_arm F cmd) end.
{ apply descent_arm_if;[apply descent_arm_off;reflexivity|apply descent_arm_if;[exact(proj1 active_child_arms)|exact(proj2 active_child_arms)]]. }
exact(B z fin node (eq_trans(evaluate_code_invariant _ _ _ _ Inval) Code) Nz Offz Choose). }
destruct Arm as [Stop|(Mem & R & p & w & P & W & Cell)].
+ left;eapply leave_word;[discriminate|exact Stop].
+ right;split.
* intro a;change(memory fin a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a);rewrite Mem;exact(invalidate_cache_value entry z node Code En Inval a).
* split;[eapply leave_word;[discriminate|exact R]|exists p,w;split;[eapply leave_word;[discriminate|exact P]|split;[eapply leave_word;[discriminate|exact W]|exact Cell]]].
Qed.
End Qz760.

Module Qz761.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c.
Import Qz75d Qz75f Qz5ec.
Definition cursor_or_empty {F} (s:state 64 F):=cursor_link s \/ has_word s(strlit "node")(n2w 0).
Definition repaired_cache (slot node a:word 64):=cache_cell node a /\ ~(slot<>n2w 0 /\ a=slot).
Lemma cache_repair_tail {F} (s v t:state 64 F) node slot:
(slot<>n2w 0 ->memory s slot=panSem.Word node) ->
(forall a,memory v a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a) ->
has_word v(strlit "slot")slot ->has_word v(strlit "r")node ->next_child_link v ->
evaluate(insert_tail,v)=(None,t) ->
cursor_or_empty t /\ forall a,memory t a=if bool_decide(repaired_cache slot node a) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Link Cached S R (p & child & Ps & Cs & Read) Tail.
pose proof(insertion_tail_heap v t slot node S R Tail) as Write.
assert(Final:forall a,memory t a=if bool_decide(repaired_cache slot node a) then panSem.Word(n2w 0) else memory s a).
{ intro a;rewrite Write,Cached;unfold repaired_cache.
destruct(bool_decide(slot<>n2w 0 /\a=slot)) eqn:Hit;destruct(bool_decide(cache_cell node a)) eqn:Cache;
destruct(bool_decide(cache_cell node a /\ ~(slot<>n2w 0 /\ a=slot))) eqn:Both;try reflexivity;
repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;
repeat match goal with H:bool_decide ?P=false|-_=>assert(~P) by(intro V;apply (proj2(bool_decide_spec _)) in V;congruence);clear H end;
try tauto;destruct Hit as [N ->];symmetry;apply Link,N. }
split;[|exact Final].
rewrite insertion_tail_shape in Tail;destruct(sequence_normal _ _ _ _ Tail) as (u & Parent & Rotate).
assert(U:has_word u(strlit "next_slot")p /\has_word u(strlit "next_node")child).
{ unfold has_word;rewrite(framed_sound (strlit "next_slot")write_parent_link eq_refl v u None Parent I),(framed_sound (strlit "next_node")write_parent_link eq_refl v u None Parent I);auto. }
destruct(rotate_child u t p child (proj1 U)(proj2 U) Rotate) as [P C].
destruct(decide(child=n2w 0)) as [->|Nonzero];[right;exact C|left].
exists p,child;split;[exact P|split;[exact C|intros Nz]].
rewrite(Cached p) in Read;destruct(bool_decide(cache_cell node p)) eqn:Cl;[injection Read as <-;contradiction|].
rewrite Final;destruct(bool_decide(repaired_cache slot node p)) eqn:H;[|exact Read].
apply bool_decide_spec in H as [H _];apply (proj2(bool_decide_spec _)) in H;congruence.
Qed.
End Qz761.

Module Qz762.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Definition row_cache_effect {F} (s t:state 64 F):=inactive(strlit "go")t \/
(cursor_or_empty t /\exists node slot,has_word s(strlit "node")node /\has_word s(strlit "slot")slot /\
forall a,memory t a=if bool_decide(repaired_cache slot node a) then panSem.Word(n2w 0) else memory s a).
Definition cache_row {F} p:=forall (s t:state 64 F),code s=guest_table ->cursor_or_empty s ->
evaluate(p,s)=(None,t) ->row_cache_effect s t.
Definition cursor_temp k:=k<>strlit "node" /\k<>strlit "slot" /\k<>strlit "go".
Lemma decl_cursor {F} k val (s:state 64 F):cursor_temp k ->cursor_or_empty s ->cursor_or_empty(set_var k val s).
Proof.
intros(Dn & Ds & Dg) [(slot & node & S & N & Old)|Z];[left;exists slot,node|right];unfold has_word in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma leave_cursor {F} k (s t:state 64 F):cursor_temp k ->cursor_or_empty t ->cursor_or_empty(leave_local s t k).
Proof.
intros(Dn & Ds & _) [(slot & node & S & N & Old)|Z];[left;exists slot,node;split;[eapply leave_word;eassumption|split;[eapply leave_word;eassumption|exact Old]]|right;eapply leave_word;eassumption].
Qed.
Lemma cache_row_decl {F} k sh e p:cursor_temp k ->@cache_row F p ->@cache_row F(Dec k sh e p).
Proof.
intros Temp B s t C Cur E;destruct(normal_decl _ _ _ _ _ _ E) as (v & z & _ & Body & ->).
destruct(B (set_var k v s) z C (decl_cursor k v s Temp Cur) Body) as [Off|(Link & node & slot & N & S & Data)].
- left;eapply leave_word;[exact(proj2(proj2 Temp))|exact Off].
- right;split;[exact(leave_cursor k s z Temp Link)|exists node,slot].
destruct Temp as (Dn & Ds & _);unfold has_word in *;cbn [set_var set_locals locals] in N,S;rewrite FLOOKUP_UPDATE in N,S;repeat destruct(decide _) in *;intuition congruence.
Qed.
Lemma null_choice_stops {F} (s t:state 64 F):has_word s(strlit "node")(n2w 0) ->inactive(strlit "go")s ->
evaluate(insert_choice,s)=(None,t) ->inactive(strlit "go")t.
Proof.
intros N Off E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
rewrite(take_true _ _ _ s (branch_guard s _ _ (n2w 0) N)) in E.
unfold inactive,has_word in *;lazymatch type of E with evaluate(?p,s)=_=>rewrite(framed_sound (strlit "go") p eq_refl s t None E I) end;exact Off.
Qed.
Theorem insert_row_cache {F}:@cache_row F insert_row.
Proof.
repeat(apply cache_row_decl;[repeat split;discriminate|]).
intros s t C Cur E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as (v & Choice & Tail).
destruct(assigned_value _ _ _ _ Reset) as (zero & [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s) in *.
assert(Off:inactive(strlit "go")entry) by(unfold inactive,has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Stop:inactive(strlit "go")v ->row_cache_effect s t).
{ intro V;left;unfold inactive,has_word;rewrite(framed_sound (strlit "go")insert_tail eq_refl v t None Tail I);exact V. }
destruct Cur as [(slot & node & S & N & Old)|Z].
- assert(Nu:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(active_choice_cache entry v node C Nu Off Choice) as [Done|(Mem & R & Child)];[apply Stop,Done|].
assert(Sv:has_word v(strlit "slot")slot).
{ unfold has_word;rewrite(framed_sound (strlit "slot")insert_choice eq_refl entry v None Choice I);unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S. }
destruct(cache_repair_tail s v t node slot Old Mem Sv R Child Tail) as [Link Data].
right;split;[exact Link|exists node,slot;auto].
- apply Stop;apply(null_choice_stops entry v);[unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z|exact Off|exact Choice].
Qed.
End Qz762.

Module Qz763.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz378.
Open Scope N_scope.
Definition clears_only (m n:word_heap):=forall a,n a=m a \/ n a=Word(n2w 0).
Definition occupied (m:word_heap)(a:word 64):N:=if bool_decide(m a=Word(n2w 0)) then 0 else 1.
Lemma zero_word_decided:bool_decide(Word(n2w 0:word 64)=Word(n2w 0))=true.
Proof. apply bool_decide_spec;reflexivity. Qed.
Lemma occupied_le m n a:clears_only m n ->occupied n a<=occupied m a.
Proof.
intros H;unfold occupied;destruct(H a) as [->|Z];[reflexivity|rewrite Z,zero_word_decided;apply N.le_0_l].
Qed.
Lemma occupied_drop m n a:clears_only m n ->n a<>m a ->occupied n a<occupied m a.
Proof.
intros H Diff;destruct(H a) as [Eq|Z];[contradiction|].
unfold occupied;rewrite Z,zero_word_decided;destruct(bool_decide(m a=Word(n2w 0))) eqn:E.
- apply bool_decide_spec in E;congruence.
- reflexivity.
Qed.
Fixpoint occupied_prefix (size:nat)(m:word_heap):N:=match size with
|O=>0|S k=>occupied_prefix k m+occupied m(n2w(N.of_nat k)) end.
Lemma prefix_cap k m:occupied_prefix k m<=N.of_nat k.
Proof.
induction k;[reflexivity|];cbn [occupied_prefix];rewrite Nat2N.inj_succ;unfold occupied;destruct(bool_decide _);lia.
Qed.
Lemma prefix_mono k m n:clears_only m n ->occupied_prefix k n<=occupied_prefix k m.
Proof.
intros H;induction k;[reflexivity|];cbn [occupied_prefix];apply N.add_le_mono;[exact IHk|apply occupied_le,H].
Qed.
Lemma prefix_drop k m n:clears_only m n ->forall i,(i<k)%nat ->
n(n2w(N.of_nat i))<>m(n2w(N.of_nat i)) ->occupied_prefix k n<occupied_prefix k m.
Proof.
intros H;induction k as [|k IH];intros i Bound Diff;[lia|];cbn [occupied_prefix].
destruct(Nat.eq_dec i k) as [->|Ne].
- pose proof(prefix_mono k m n H);pose proof(occupied_drop m n _ H Diff);lia.
- specialize(IH i ltac:(lia) Diff);pose proof(occupied_le m n (n2w(N.of_nat k)) H);lia.
Qed.
Definition occupied_heap:=occupied_prefix(N.to_nat(dimword 64)).


Lemma nat_projection_lt a b:a<b ->(N.to_nat a<N.to_nat b)%nat.
Proof. lia. Qed.
End Qz763.

Module Qz764.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz762 Qz763.


Local Opaque occupied_heap.
Definition changed_heap {F} (s t:state 64 F):=exists a,memory t a<>memory s a.
Theorem continuing_row_heap {F} (s t:state 64 F):
code s=guest_table ->cursor_or_empty s ->evaluate(insert_row,dec_clock s)=(None,t) ->
~inactive(strlit "go")t ->cursor_or_empty t /\clears_only(memory s)(memory t).
Proof.
intros Code Link E Active;destruct(insert_row_cache (dec_clock s) t Code Link E) as [Stop|(Next & node & slot & _ & _ & Foot)].
- contradiction.
- split;[exact Next|];intro a;rewrite Foot;destruct(bool_decide(repaired_cache slot node a));auto.
Qed.
Inductive continuing_insert_prefix {F} (s:state 64 F):state 64 F->N->Prop:=
| here_insert_prefix:continuing_insert_prefix s s 0
| extend_insert_prefix u t k:continuing_insert_prefix s u k ->
evaluate(insert_row,dec_clock u)=(None,t) ->~inactive(strlit "go")t ->
continuing_insert_prefix s t (k+if bool_decide(changed_heap u t) then 1 else 0).
End Qz764.

Module Qz765.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz3a0.
Definition changing_slots:=map strlit ["node";"slot";"level";"result";"go"].
Definition words_in {F} names (s:state 64 F):=forall key,List.In key names ->exists w,has_word s key w.
Fixpoint encode_slots {F} names (s:state 64 F):N:=match names with
|[]=>0|key::tail=>ordered_index w2n s key+dimword 64*encode_slots tail s end.
Definition bank_size (names:list mlstring):=dimword 64^N.of_nat(List.length names).
Lemma slot_bank_bound {F} names (s:state 64 F):encode_slots names s<bank_size names.
Proof.
unfold bank_size;induction names as [|a xs IH];[reflexivity|];cbn [List.length encode_slots];rewrite Nat2N.inj_succ,N.pow_succ_r'.
assert(B:ordered_index w2n s a<dimword 64).
{ unfold ordered_index;destruct(FLOOKUP(locals s)a) as [[[w]| |]|];try reflexivity;apply w2n_lt. }
change(dimword 64) with 18446744073709551616 in *;lia.
Qed.
Lemma bank_injection {F} names (s t:state 64 F):
words_in names s ->words_in names t ->encode_slots names s=encode_slots names t ->
forall k,List.In k names ->FLOOKUP(locals s)k=FLOOKUP(locals t)k.
Proof.
induction names as [|a xs IH];intros S T E k M;[inversion M|].
destruct(S a (or_introl eq_refl)) as (v & V);destruct(T a (or_introl eq_refl)) as (w & W).
cbn [encode_slots] in E;rewrite(ordered_index_word _ _ _ _ V),(ordered_index_word _ _ _ _ W) in E.
assert(C:encode_slots xs s=encode_slots xs t /\w2n v=w2n w).
{ pose proof(w2n_lt v);pose proof(w2n_lt w);change(dimword 64) with 18446744073709551616 in *;lia. }
destruct C as [Tail Word];destruct M as [<-|Inside].
- unfold has_word in V,W;rewrite V,W;apply(f_equal (@n2w 64)) in Word;rewrite !n2w_w2n in Word;congruence.
- eapply IH;[intros y Y;exact(S y(or_intror Y))|intros y Y;exact(T y(or_intror Y))|exact Tail|exact Inside].
Qed.
Lemma row_keeps_scalar_slots {F} names (s t:state 64 F):
words_in names s ->evaluate(insert_row,s)=(None,t) ->words_in names t.
Proof.
intros B E k H;destruct(B k H) as (w & W).
pose proof(shape_checked_sound k insert_row eq_refl s t None E I) as Sh.
unfold slot_shape in Sh;unfold has_word in *;rewrite W in Sh.
destruct(FLOOKUP(locals t)k) as [[[v]| |]|];try discriminate Sh;exists v;reflexivity.
Qed.
End Qz765.

Module Qz766.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz3a0.
Import Qz765 Qz67 Qz40 Qz2cb.
Definition writable (names:list mlstring) k:=existsb(fun x=>bool_decide(k=x))names.
Fixpoint writes_locals names (p:prog 64):bool:=match p with
|Dec k _ _ b|DecCall k _ _ _ b=>writes_locals(k::names)b
|Seq a b|If _ a b=>writes_locals names a && writes_locals names b
|Assign Local k _|panLang.Call(Some(Some(Local,k),None)) _ _=>writable names k
|panLang.Call(Some(None,None)) _ _|panLang.Store _ _|panLang.Skip|panLang.Return _=>true
|_=>false end.
Definition same_outside {F} names (s t:state 64 F):=forall k,~List.In k names ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Lemma outside_bind {F} names key (s z u:state 64 F) v:
same_outside(key::names)(set_var key v(set_locals(locals s)z))u ->
same_outside names s(leave_local s u key).
Proof.
intros H k D;destruct(decide(k=key)) as [->|Dif].
- unfold leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
- rewrite(leave_other_local s u key k ltac:(congruence)),H by (cbn;intuition congruence).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma writable_distinct names k key:writable names key=true ->~List.In k names ->k<>key.
Proof.
intros H D ->;apply existsb_exists in H as (v & Inside & Eq);apply bool_decide_spec in Eq;congruence.
Qed.
Theorem writes_locals_sound {F} p:forall names,writes_locals names p=true ->forall (s t:state 64 F),
evaluate(p,s)=(None,t) ->same_outside names s t.
Proof.
induction p;intros names Q st fin E;cbn [writes_locals] in Q;try discriminate Q.
all:try solve[intros k D;lazymatch type of E with evaluate(?cmd,?initial)=(None,?last)=>exact(framed_sound k cmd eq_refl initial last None E I) end].
- destruct(normal_decl _ _ _ _ _ _ E) as(v & u & _ & Run & ->).
eapply(outside_bind names m st st u v);destruct st;exact(IHp _ Q _ _ Run).
- destruct v;try discriminate Q;intros k D;refine(framed_sound k (Assign Local m e) _ st fin None E I).
cbn [framed];apply Bool.negb_true_iff;destruct(bool_decide(k=m)) eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(writable_distinct names k m Q D Eq).
- destruct(sequence_normal _ _ _ _ E) as(u & A & B);apply andb_true_iff in Q as [Qa Qb].
intros k D;rewrite(IHp2 _ Qb u fin B k D);apply(IHp1 _ Qa st u A k D).
- apply andb_true_iff in Q as [Qa Qb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as [[[[kind key]|][handler|]]|];try destruct kind;try discriminate Q.
all:intros k D;lazymatch type of E with evaluate(?cmd,?a)=(None,?b)=>refine(framed_sound k cmd _ a b None E I) end;cbn [framed];try reflexivity.
apply Bool.negb_true_iff;destruct(bool_decide(k=key)) eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(writable_distinct names k key Q D Eq).
- destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & _ & _ & _ & Run & ->).
exact(outside_bind names m st z u val (IHp _ Q _ _ Run)).
Qed.
Example row_writes_checked:writes_locals changing_slots insert_row=true.
Proof. reflexivity. Qed.
Lemma row_outside_slots {F} (s t:state 64 F):evaluate(insert_row,s)=(None,t) ->same_outside changing_slots s t.
Proof. apply(writes_locals_sound insert_row changing_slots row_writes_checked). Qed.
End Qz766.

Module Qz767.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz8c Qz54 Qz55 Qz56 Qz89 Qz76.
Definition forget_heap {F} (s:state 64 F):=set_memory(fun _=>panSem.Word(n2w 0))s.
Definition insertion_ambient {F} (s:state 64 F):=forget_heap(Qz54.state_frame s).
Definition quiet_normal {F} p:=forall (s t:state 64 F),code s=guest_table ->evaluate(p,s)=(None,t) ->
insertion_ambient t=insertion_ambient s.
Local Opaque guest_table.
Definition min_only f:=bool_decide(f=strlit "min").
Lemma read_body_ambient {F} allow f ps p sh:
@observed_env F _ (@forget_heap F) allow ->FLOOKUP guest_table f=Some(ps,(p,sh)) ->
Qz55.read_only allow p=true ->@observed_call F _ (@forget_heap F) f.
Proof.
intros Env D Q vs b ls rt L;unfold lookup_code in L;rewrite D in L.
lazymatch type of L with (if ?ok then _ else _)=_=>destruct ok in L end;[|discriminate L].
injection L as <- _ _;exact(read_only_observation (@forget_heap F) allow Env p Q).
Qed.
Lemma min_ambient_env {F}:@observed_env F _ (@forget_heap F) min_only.
Proof.
intros f H;apply bool_decide_spec in H;subst f.
refine(read_body_ambient no_reads _ [(strlit "a",One);(strlit "b",One)] (function_body guestFn_min) One _ _ _).
- intros name X;discriminate X.
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma prefix_ambient {F}:@observed_call F _ (@forget_heap F)(strlit "common_prefix_length").
Proof.
refine(read_body_ambient min_only _ [(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)] (function_body guestFn_common_prefix_length) One min_ambient_env _ _).
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma readonly_quiet {F} p:Qz55.read_only no_reads p=true ->@quiet_normal F p.
Proof. intros Q s t Code E;exact(read_only_observation (@forget_heap F) no_reads (fun _ X=>False_rect _ (Bool.diff_false_true X)) _ Q s t None Code E). Qed.
Lemma quiet_store {F} a b:@quiet_normal F (panLang.Store a b).
Proof.
intros s t _ E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s a) as [[[p]| |]|],(eval s b) as [v|];try discriminate E.
destruct(mem_stores _ _ _ _) in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Lemma quiet_seq {F} p q:@quiet_normal F p ->@quiet_normal F q ->@quiet_normal F(Seq p q).
Proof.
intros P Q s t C E;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
exact(eq_trans(Q u t (eq_trans(evaluate_code_invariant _ _ _ _ A)C) B)(P s u C A)).
Qed.
Lemma quiet_if {F} g p q:@quiet_normal F p ->@quiet_normal F q ->@quiet_normal F(If g p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[exact(P s t C E)|exact(Q s t C E)].
Qed.
Lemma quiet_invalidate {F}:@quiet_normal F invalidate_site.
Proof.
intros s t Code E;destruct(ordinary_call_exit _ _ _ _ _ E I) as (vs & b & ls & rt & val & u & _ & Look & Run & _ & ->).
unfold lookup_code in Look;rewrite Code,invalidate_lookup in Look.
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as <- _ _;destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (y & B & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & C & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
change(insertion_ambient z=insertion_ambient s).
rewrite(quiet_store _ _ y z (eq_trans(evaluate_code_invariant _ _ _ _ B)(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)) C).
rewrite(quiet_store _ _ x y (eq_trans(evaluate_code_invariant _ _ _ _ A)Code) B).
exact(quiet_store _ _ (set_locals ls(dec_clock s)) x Code A).
Qed.
End Qz767.

Module Qz768.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz8c Qz54 Qz55 Qz56 Qz89 Qz76.
Import Qz767.
Local Opaque guest_table evaluate.
Definition live_ambient {F} p:=forall (s t:state 64 F),code s=guest_table ->inactive(strlit "go")s ->
evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/insertion_ambient t=insertion_ambient s.
Lemma quiet_live {F} p:@quiet_normal F p ->@live_ambient F p.
Proof. intros Q s t C _ E;right;exact(Q s t C E). Qed.
Lemma frozen_live {F} p:framed(strlit "go")p=true ->@live_ambient F p.
Proof. intros Q s t C Off E;left;unfold inactive,has_word in *;rewrite(framed_sound _ _ Q s t None E I);exact Off. Qed.
Lemma if_live {F} g p q:@live_ambient F p ->@live_ambient F q ->@live_ambient F(If g p q).
Proof.
intros P Q s t C Off E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[exact(P s t C Off E)|exact(Q s t C Off E)].
Qed.
Lemma prefix_live {F} p q:framed(strlit "go")p=true ->@quiet_normal F p ->@live_ambient F q ->@live_ambient F(Seq p q).
Proof.
intros G P Q s t C Off E;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
assert(U:inactive(strlit "go")u) by(unfold inactive,has_word;rewrite(framed_sound _ _ G s u None A I);exact Off).
destruct(Q u t (eq_trans(evaluate_code_invariant _ _ _ _ A) C) U B) as [Stop|Same];[auto|right;exact(eq_trans Same(P s u C A))].
Qed.
Lemma dec_live {F} k sh e p:k<>strlit "go" ->@live_ambient F p ->@live_ambient F(Dec k sh e p).
Proof.
intros D P s t C Off E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
assert(U:inactive(strlit "go")(set_var k v s)) by(unfold inactive,has_word in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P (set_var k v s) u C U Run) as [Stop|Same];[left;eapply leave_word;eassumption|right;exact Same].
Qed.
Lemma prefix_call_live {F} k sh f args p:k<>strlit "go" ->@observed_call F _ (@forget_heap F) f ->
@live_ambient F p ->@live_ambient F(DecCall k sh f args p).
Proof.
intros D Read P s t C Off E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & _ & Look & Run & Body & ->).
rewrite C in Look;pose proof(Read vs pc ls rt Look (set_locals ls(dec_clock s)) z _ C Run) as Same.
set(entry:=set_var k v(set_locals(locals s)z)) in *.
assert(U:inactive(strlit "go")entry) by(unfold inactive,has_word,entry in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P entry u (eq_trans(evaluate_code_invariant _ _ _ _ Run) C) U Body) as [Z|Pass].
- left;eapply leave_word;eassumption.
- right;exact(eq_trans Pass Same).
Qed.
Lemma quiet_fail_guard {F} g args:@quiet_normal F (If g (panLang.Call(Some(None,None))(strlit "mpt_fail")args) panLang.Skip).
Proof. intros s t C E;rewrite(mpt_fail_guard g args s t C E);reflexivity. Qed.
Theorem choice_live {F}:@live_ambient F insert_choice.
Proof.
repeat first [solve[apply frozen_live;reflexivity]|solve[apply quiet_live,readonly_quiet;reflexivity]|
apply if_live|apply dec_live;[discriminate|]|apply prefix_call_live;[discriminate|exact prefix_ambient|]|
apply prefix_live;[reflexivity|first[apply quiet_fail_guard|apply quiet_invalidate]|]].
Qed.
Lemma tail_quiet {F}:@quiet_normal F insert_tail.
Proof. rewrite insertion_tail_shape;apply quiet_seq;[apply quiet_if;[apply readonly_quiet;reflexivity|apply quiet_store]|apply readonly_quiet;reflexivity]. Qed.
Definition quiet_or_off {F} p:=forall (s t:state 64 F),code s=guest_table ->evaluate(p,s)=(None,t) ->
inactive(strlit "go")t \/insertion_ambient t=insertion_ambient s.
Lemma scope_quiet_or_off {F} k sh e p:k<>strlit "go" ->@quiet_or_off F p ->@quiet_or_off F(Dec k sh e p).
Proof.
intros D P s t C E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Body & ->).
destruct(P (set_var k v s) u C Body) as [Off|Same];[left;eapply leave_word;eassumption|right;exact Same].
Qed.
Theorem row_quiet_or_off {F}:@quiet_or_off F insert_row.
Proof.
repeat(apply scope_quiet_or_off;[discriminate|]);intros s t C E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as (v & Choose & Tail).
destruct(assigned_value _ _ _ _ Reset) as (zero & [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s) in *.
assert(Off:inactive(strlit "go")entry) by(unfold inactive,has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(choice_live entry v C Off Choose) as [V|Same].
- left;unfold inactive,has_word;rewrite(framed_sound (strlit "go")insert_tail eq_refl v t None Tail I);exact V.
- right;exact(eq_trans(tail_quiet v t (eq_trans(evaluate_code_invariant _ _ _ _ Choose)C) Tail)Same).
Qed.
End Qz768.

Module Qz769.
Import Base Classical.
Import panLang.
Import panSem.
Import Qz10 Qz6e6.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Walk.
Context {F X:Type} (p:prog 64) (charge:prog 64->N) (valid:state 64 F->Prop)
(phase index:state 64 F->N) (environment:state 64 F->X) (size terminal edge:N).
Hypothesis index_bound:forall s,valid s ->index s<size.
Hypothesis restore:forall s u,valid s ->valid u ->index s=index u ->environment s=environment u ->
set_clock(clock s)u=s.
Hypothesis advance:forall s r t k,valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work charge p s=Some k ->
k<=terminal \/ exists u h,valid u /\clock u<clock s /\phase u<=phase s /\
(phase u=phase s ->environment u=environment s) /\
evaluate(p,u)=(r,t) /\source_work charge p u=Some h /\ k<=edge+h.
Definition visit_id (s:state 64 F):=phase s*size+index s.
Lemma equal_id s u:valid s ->valid u ->visit_id s=visit_id u ->phase s=phase u /\index s=index u.
Proof.
intros S U;unfold visit_id;pose proof(index_bound s S);pose proof(index_bound u U);intro E.
destruct(N.lt_trichotomy (phase s)(phase u)) as [L|[Eq|G]];[|subst;split;lia|].
all:exfalso;first [assert((phase s+1)*size<=phase u*size) by(apply N.mul_le_mono_r;lia)|
assert((phase u+1)*size<=phase s*size) by(apply N.mul_le_mono_r;lia)];nia.
Qed.
Theorem phased_fine_work s r t k:valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work charge p s=Some k ->k<=terminal+edge*((1+phase s)*size).
Proof.
intros S Run Done Work.
assert(Trace:forall f st j,clock st=f ->valid st ->evaluate(p,st)=(r,t) ->source_work charge p st=Some j ->
exists path:list N,NoDup path /\(forall id,In id path ->exists u,valid u /\id=visit_id u /\
clock u<=f /\phase u<=phase st /\(phase u=phase st ->environment u=environment st) /\evaluate(p,u)=(r,t)) /\
j<=terminal+edge*N.of_nat(length path)).
{ induction f as [f IH] using (well_founded_induction N.lt_wf_0).
intros st j <- V E W;destruct(advance st r t j V E Done W) as [Stop|(u & h & Vu & Lt & Le & Env & EU & WU & Paid)].
- exists [];split;[constructor|split;[intros x H;inversion H|cbn;lia]].
- destruct(IH (clock u) Lt u h eq_refl Vu EU WU) as (xs & ND & Seen & Cost).
exists(visit_id st::xs);split.
+ constructor;[|exact ND];intro In0;destruct(Seen _ In0) as (z & Vz & Id & Cl & Ph & Same & EZ).
destruct(equal_id st z V Vz Id) as [P K].
apply(terminating_repeat_changes_state p st z t r ltac:(lia) E EZ Done).
apply(restore st z V Vz K);rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
+ split.
* intros x [<-|Member];[exists st;repeat split;auto;lia|].
destruct(Seen x Member) as (z & Vz & Id & Cl & Ph & Same & EZ).
exists z;split;[exact Vz|split;[exact Id|split;[lia|split;[lia|split;[|exact EZ]]]]].
intro Eq;rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
* cbn [length];rewrite Nat2N.inj_succ;nia. }
destruct(Trace (clock s) s k eq_refl S Run Work) as (xs & ND & Seen & Cost).
set(cap:=(1+phase s)*size).
assert(Incl:incl xs (List.map N.of_nat (seq 0 (N.to_nat cap)))).
{ intros x I;destruct(Seen x I) as (u & V & -> & _ & Le & _).
apply in_map_iff;exists(N.to_nat(visit_id u));split;[apply N2Nat.id|apply in_seq].
assert(visit_id u<cap) by(unfold visit_id,cap;pose proof(index_bound u V);pose proof(N.mul_le_mono_r _ _ size Le);nia);lia. }
pose proof(NoDup_incl_length ND Incl) as Count;rewrite length_map,length_seq in Count;unfold cap in Count;nia.
Qed.
End Walk.
End Qz769.

Module Qz76a.
Import Base.
Import panLang.
Import panSem.
Import Qz22 Qz20 Qz10.
Import List.
Import ListNotations.
Open Scope N_scope.

Import words.
Import panProps.
Import Qzf Qz7f Qz18 Qz11.
Import Qz769.
Theorem phased_while_fine {F X} charge g b (valid:state 64 F->Prop)
(phase index:state 64 F->N)(env:state 64 F->X) size price:
@fine_budget F charge b price ->(forall s,valid s ->mapped s) ->
(forall s,valid s ->index s<size) ->
(forall s u,valid s ->valid u ->index s=index u ->env s=env u ->set_clock(clock s)u=s) ->
(forall s r u,valid s ->0<clock s ->evaluate(b,dec_clock s)=(r,u) ->repeats_loop r=true ->
(valid u /\phase u<=phase s /\(phase u=phase s ->env u=env s)) \/ enters_loop g u=false) ->
forall s r t k,valid s ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->
source_work charge (While g b) s=Some k ->
k<=charge(While g b)+(charge(While g b)+price)*(1+(1+phase s)*size).
Proof.
intros cost Map Index Restore Step start r t k V Run NT Work;set(guard:=charge(While g b)).
assert(Bound:k<=guard+(guard+price)+(guard+price)*((1+phase start)*size)).
{ eapply(phased_fine_work (While g b) charge valid phase index env size (guard+(guard+price)) (guard+price) Index Restore);
[|exact V|exact Run|exact NT|exact Work].
intros s out st h small E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|xs|nm xs]|];try solve [left;injection W as <-;unfold guard;lia].
destruct (bool_decide (v=n2w 0));cbn [negb andb] in W,E;[left;injection W as <-;unfold guard;lia|].
destruct (clock s=?0) eqn:Z;[left;injection W as <-;unfold guard;lia|apply N.eqb_neq in Z].
cbn [andb negb] in W. destruct (evaluate(b,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total charge b (dec_clock s)) as [j J].
pose proof (cost (dec_clock s) _ _ _ (Map s small) B nt J) as cap.
rewrite <-source_work_unfold,J in W.
destruct (repeats_loop res) eqn:R.
2:{ left;injection W as <-;unfold guard;lia. }
assert (tail:evaluate(While g b,u)=(out,st)) by (destruct res as [res|];[destruct res|];try discriminate R;exact E).
destruct (source_work_total charge (While g b) u) as [a A];rewrite A in W;injection W as <-.
destruct(Step s res u small ltac:(lia) B R) as [(U & Le & Stable)|stop].
- right;exists u,a;pose proof(evaluate_clock _ _ _ _ B) as Less.
cbn [clock dec_clock set_clock] in Less.
split;[exact U|split;[lia|split;[exact Le|split;[exact Stable|split;[exact tail|split;[exact A|unfold guard;lia]]]]]].
- rewrite source_work_unfold in A;cbn [work_layer] in A;rewrite stop in A;injection A as <-;left;unfold guard;lia. }
unfold guard in *;nia.
Qed.
End Qz76a.

Module Qz76b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz764 Qz763 Qz766 Qz765 Qz768 Qz767 Qz762 Qz76a Qz54 Qzb3 Qz207 Qz7c Qz10 Qzf.
Import FunctionalExtensionality.
Definition fallback_state {F} (entry s:state 64 F):=mapped s /\cursor_or_empty s /\
words_in changing_slots s /\same_outside changing_slots entry s.
Definition insertion_environment {F} (s:state 64 F):=(memory s,insertion_ambient s).
Lemma reconstruct_insert_state {F} (entry s u:state 64 F):
fallback_state entry s ->fallback_state entry u ->
encode_slots changing_slots s=encode_slots changing_slots u ->
insertion_environment s=insertion_environment u ->set_clock(clock s)u=s.
Proof.
intros (_ & _ & Ws & Fs) (_ & _ & Wu & Fu) Bank [= Mem Env].
assert(Loc:locals u=locals s).
{ apply fmap_eq_flookup;intro key;destruct(classical_dec(List.In key changing_slots)) as [In0|Out].
- symmetry;exact(bank_injection changing_slots s u Ws Wu Bank key In0).
- rewrite(Fs key Out),(Fu key Out);reflexivity. }
clear Ws Wu Fs Fu Bank;destruct s,u;cbn in *;subst;reflexivity.
Qed.
Definition insertion_fallback_iterations:=1+(1+dimword 64)*bank_size changing_slots.
Definition insertion_fallback_loop:=4+(4+segment_price insert_row insert_step_ticks)*insertion_fallback_iterations.
Lemma row_no_continue {F} (s t:state 64 F):evaluate(insert_row,s)<>(Some panSem.Continue,t).
Proof. exact(Qzb3.no_continue_checked insert_row eq_refl s t). Qed.
Local Opaque occupied_heap bank_size encode_slots insert_row segment_price.
End Qz76b.

Module Qz76c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz764 Qz763 Qz766 Qz765 Qz768 Qz767 Qz762 Qz76a Qz54 Qzb3 Qz207 Qz7c Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz76b Qz2d9.
Definition fallback_entry_price:=declaration_work insertion_prologue
(1+insertion_fallback_loop+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque insertion_fallback_loop.
End Qz76c.

Module Qz76d.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Qz369 Qzb3 Qzc7 Qz80 Qz2d8 Qz1d6 Qz76 Qzb7 Qz1ee Qz7b.
Import Qz1e Qz723 Qz6d8 Qz2d6 Qz75a.
Import Qz76c.
Definition fallback_set_price:=Eval vm_compute in match normal_lookup
(insertion_wrapper_table fallback_entry_price)(strlit "mpt_set") with Some n=>n|None=>0 end.
End Qz76d.

Module Qz76e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.



Definition bounded_address_array {F}(s:state 64 F)(tab array:word 64) (count:N):=
forall j,j<count ->let slot:=indexed_word array (n2w j) 8 in
w2n slot+8<=w2n tab /\exists key,memory s slot=panSem.Word key /\w2n key+27<=w2n tab.
End Qz76e.

Module Qz76f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Definition listed_address_slot := Op asm.Add[Var Local(strlit "al_addrs");
Panop Mul[increment warm_index(n2w 1);panLang.Const(n2w 8)]] : exp 64.
Definition listed_address_store := panLang.Store listed_address_slot (panLang.Load One(increment(strlit "acc")(n2w 0))).
Definition first_address_store : prog 64 := panLang.Store (Var Local(strlit "al_addrs")) (panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])).
Import Qz173 Qze6 Qzdf.
Definition listed_address_loop:prog 64:=match find_binding(strlit "al_addrs")tx_body with
|Some(DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Dec _ _ _ (Seq loop _)))))=>loop
|_=>panLang.Skip end.


Lemma array_slot_number array j:w2n array+j*8<dimword 64 ->
w2n(indexed_word array(n2w j)8)=w2n array+j*8.
Proof. intro Small;unfold indexed_word;rewrite word_mul_n2w;apply frame_slot_offset;exact Small. Qed.
Lemma extend_address_array {F}(s t:state 64 F) tab array j key:
bounded_address_array s tab array j ->w2n array+(j+1)*8<=w2n tab ->w2n key+27<=w2n tab ->
memory t(indexed_word array(n2w j)8)=panSem.Word key ->
(forall cell,cell<>indexed_word array(n2w j)8 ->memory t cell=memory s cell) ->
bounded_address_array t tab array (j+1).
Proof.
intros B End Low W Keep i I;pose proof(w2n_lt tab) as Fit;pose proof(array_slot_number array j ltac:(lia)) as Last.
destruct(N.eq_dec i j) as[->|Ne].
- split;[lia|exists key;auto].
- destruct(B i ltac:(lia)) as(R & k & V & K);split;[exact R|exists k;split;[|exact K]].
rewrite Keep;[exact V|intro Eq;pose proof(array_slot_number array i ltac:(lia)) as Earlier;rewrite Eq in Earlier;lia].
Qed.
Lemma copy_address_value {F}(s t:state 64 F) a e dst src w:
eval s a=Some(ValWord dst) ->eval s e=Some(ValWord src) ->memory s src=panSem.Word w ->
evaluate(panLang.Store a (panLang.Load One e),s)=(None,t) ->
memory t dst=panSem.Word w /\forall cell,cell<>dst ->memory t cell=memory s cell.
Proof.
intros A S Mem Run;pose proof Run as R;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite A in R.
destruct(eval s(panLang.Load One e)) as[v|] eqn:L in R;[|discriminate].
destruct(scalar_load_word s e v L) as(k & ->);pose proof(read_cell_word s e src k S L) as Cell;rewrite Mem in Cell;injection Cell as <-.
exact(proj2(stored_word s t a _ dst w A L Run)).
Qed.
Lemma first_address_initialized {F}(s t:state 64 F) tab array be key:
has_word s(strlit "al_addrs")array ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n array+8<=w2n tab ->w2n key+27<=w2n tab ->
evaluate(first_address_store,s)=(None,t) ->bounded_address_array t tab array 1.
Proof.
intros A Be Cell Room Low Run.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite Be;reflexivity. }
destruct(copy_address_value s t (Var Local(strlit "al_addrs")) _ array _ key A Ptr Cell Run) as(W & Frame).
assert(Z:indexed_word array(n2w 0)8=array) by(unfold indexed_word;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
apply(extend_address_array s t tab array 0 key);[intros j J;lia|lia|exact Low|rewrite Z;exact W|rewrite Z;exact Frame].
Qed.
Lemma listed_address_initialized {F}(s t:state 64 F) tab array j record key:
has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->has_word s(strlit "acc")record ->
memory s record=panSem.Word key ->w2n array+(j+2)*8<=w2n tab ->w2n key+27<=w2n tab ->
bounded_address_array s tab array (j+1) ->evaluate(listed_address_store,s)=(None,t) ->
bounded_address_array t tab array (j+2).
Proof.
intros A I Rec Cell Room Low Old Run.
assert(Dst:eval s listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite A,(increment_eval s _ _ _ I).
unfold indexed_word;rewrite word_add_n2w;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval s _ _ (n2w 0) Rec) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value s t _ _ _ record key Dst Src Cell Run) as(W & Keep).
replace (j+2) with ((j+1)+1) by lia;apply(extend_address_array s t tab array (j+1) key Old ltac:(lia) Low W Keep).
Qed.
End Qz76f.

Module Qz770.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Local Opaque evaluate guest_table.
Theorem new_message_heap_prefix {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\ret=ValWord m /\
(w2n m+176<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(cleared_range st z m 176 _ eq_refl eq_refl ltac:(reflexivity) Room Clear) as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End Qz770.

Module Qz771.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz3b5 Qze6 Qzf7.
Import Qz3b7 Qz32b Qz3b6 Qz31b.
Local Opaque guest_table guestAst evaluate.
Theorem timed_message_operand {F} mark fn body arg sites (start en:state 64 F) msg:
caller_catalogue mark fn body arg sites ->code start=guest_table ->reached Qz1e.entry_call start body en ->has_word en(strlit "msg")msg ->
exists p s,clock en<clock s /\List.In p sites /\reached Qz1e.entry_call start p s /\has_word s arg msg /\memory_globals en=memory_globals s.
Proof.
intros ((D & P) & Header & Off & Initial & Fn & Only & Args) C R Ptr.
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start en body C Initial Off R Header) as(p & s & At & Edge & [Bad|(f & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold message_named in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ C At Marked) as Member;change(List.In p (route_sites fn)) in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg]) by(destruct p;cbn [calls_here] in Args,Here;tauto || congruence || intuition congruence).
subst xs;destruct Enter as(vs & A & L & Tick).
cbn [extra.OPT_MMAP eval] in A;destruct(FLOOKUP(locals s)arg) as[v|] eqn:V in A;[injection A as <-|discriminate].
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate].
unfold has_word in Ptr;cbn [set_locals locals] in Ptr;change(Some v=Some(ValWord msg)) in Ptr;injection Ptr as ->.
exists p,s;split;[change(clock s-1<clock s);lia|auto].
Qed.
Theorem timed_root_message {F}(start x:state 64 F) msg:code start=guest_table ->
reached Qz1e.entry_call start root_open x ->has_word x(strlit "msg")msg ->
exists en,clock x=clock en /\reached Qz1e.entry_call start process_body en /\has_word en(strlit "msg")msg /\memory_globals x=memory_globals en.
Proof.
intros C Site Msg;destruct root_parent_chain as(A & B & D & G).
destruct(recover_sole_parent _ _ _ _ _ A C Site eq_refl) as(s1 & At1 & E1).
destruct(recover_sole_parent _ _ _ _ _ B C At1 eq_refl) as(s2 & At2 & E2).
destruct(recover_sole_parent _ _ _ _ _ D C At2 eq_refl) as(s3 & At3 & E3).
destruct(recover_sole_parent _ _ _ _ _ G C At3 eq_refl) as(en & At & E).
change(child_run (Seq depth_guard_command guarded_open) en guarded_open s3) in E.
inversion E;subst;match goal with R:evaluate(depth_guard_command,_)=(None,_) |- _=>apply depth_guard_state in R;subst end.
unfold guarded_open in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
unfold parent_bind in E2;inversion E2;subst;unfold parent_cont_bind in E1;inversion E1;subst.
exists en;split;[reflexivity|];split;[exact At|split;[|reflexivity]];unfold has_word in Msg|-*;cbn [set_locals set_var locals] in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem timed_snapshot {F}(start x:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start process_launch_tail x ->exists s z,clock x<=clock s /\
reached Qz1e.entry_call start prepared s /\evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Edge) as T1.
apply before_start_exact in Mark;subst p;unfold snapshot_before_start in Edge;inversion Edge;subst.
destruct(reached_incoming _ _ _ D1 P1 Qz1e.entry_call start z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Step) as T2.
apply snapshot_bind_exact in Mark;subst p.
assert(Mem:memory_globals z=memory_globals v /\exists w,has_word z(strlit "snapshot")w).
{ unfold root_snapshot_bind in Step;inversion Step;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(shaped_one a H) as[w ->];exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n"))) eq_refl st last _ (path_code _ _ Code _ _ R) B) end. }
destruct(reached_incoming _ _ _ D2 P2 Qz1e.entry_call start v root_snapshot_bind Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as T3.
apply prepared_exact in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|auto].
Qed.


Theorem timed_preparation_origin {F}(start s:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start prepared s ->exists x u en z ret,clock s<=clock x /\
reached Qz1e.entry_call start root_open x /\
reached Qz1e.entry_call start (function_body guestFn_frame_open) en /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
has_word en(strlit "kind")(n2w 0) /\ (exists msg,has_word en(strlit "msg")msg /\has_word x(strlit "msg")msg) /\memory_globals en=memory_globals x /\ memory_globals u=memory_globals z /\
reached Qz1e.entry_call start after_open_site u /\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A & B & D).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl) as(u & Ready & Step);pose proof(child_clock_bound _ _ _ _ Step) as T1;unfold after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);pose proof(child_clock_bound _ _ _ _ Next) as T2;unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(child_clock_bound _ _ _ _ Call) as T3.
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|];split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End Qz771.

Module Qz772.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz4a5.
Import Qz4a6 Qz4f9 Qze4 Qzdf.
Definition budget_node:=match split_launch launch_tail with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition budget_mark(p:prog 64):=match p with Dec k One (Op asm.Sub [Const w;RField 0 _]) _=>bool_decide(k=strlit "regular_budget")&&bool_decide(w=n2w 16777216)|_=>false end.
Definition validated_tail:=match charge_binding with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition validate_to_budget:=spine_route budget_mark charge_binding.
Definition after_validate_steps:=spine_route budget_mark validated_tail.
Definition gas_store_site:=root_stores root_after_stores.
Definition after_regular_budget:=match budget_node with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition after_min_binding:=match after_regular_budget with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.






Example validation_budget_checked:unique_route validate_to_budget budget_mark charge_binding budget_node /\slot_route(strlit "intrinsic")after_validate_steps validated_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma validation_tail_checks:unique_route after_validate_steps budget_mark validated_tail budget_node.
Proof. exact(proj2(proj1 validation_budget_checked)). Qed.
End Qz772.

Module Qz773.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz175 Qz174 Qzc Qz10 Qzf7 Qze0 Qzfc Qz2e9 Qz17b Qze7 Qz17a Qz5 Qz3 Qz81 Qzd4 Qz1 Qz8c Qz55.
Open Scope N_scope.

Definition funding_prefix:=before_mark process_message_binding root_after_stores.









Local Opaque evaluate guest_table root_after_stores message_continuation function_body.
Local Lemma single_binding table (fn key:mlstring) (body:prog 64) (m:word 64) pc ls rt:
FLOOKUP table fn=Some([(key,One)],(body,One)) ->
lookup_code table fn [ValWord m]=Some(pc,(ls,rt)) ->
pc=body /\FLOOKUP ls key=Some(ValWord m).
Proof.
intros D;unfold lookup_code;rewrite D;cbn [List.length];destruct(_ && _)%bool;
[intros [= <- <- <-];split;[reflexivity|change (FLOOKUP (FEMPTY |+ (key,ValWord m)) key=Some(ValWord m));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]|discriminate].
Qed.
End Qz773.

Module Qz774.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0 Qz55.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz4a5.
Import Qz4a6 Qz4f9 Qze4 Qzdf.
Import Qz772 Qzef.
Import lemmas.
Lemma budget_origin {F}(start s:state 64 F):code start=guest_table ->reached Qz1e.entry_call start budget_node s ->
exists regular floor,FLOOKUP(locals s)(strlit "intrinsic")=Some(intrinsic_tuple regular floor) /\w2n regular<=16777216.
Proof.
intros C At;pose proof(proj1 validation_budget_checked) as Plan.
destruct(recover_route _ _ _ _ _ _ Plan C At) as(pre & R & Steps).
change(follows_route(binding_tail::after_validate_steps) charge_binding pre budget_node s) in Steps.
destruct Steps as(q & u & [= <-] & Edge & More).
assert(Cp:code pre=guest_table) by exact(path_code _ _ C _ _ R).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Plan Cp Edge) as(pc & ls & rt & value & z & Enter & B & ->).
destruct Enter as(vs & A & L & _).
assert(Fn:FLOOKUP guest_table(strlit "validate_transaction")=Some([(strlit "tx",One);(strlit "sender",One)],(function_body guestFn_validate_transaction,Comb[One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cp Fn L) as ->.
destruct(validate_gas_terms (set_locals ls(dec_clock pre)) _ _ Cp B) as(gas & reg & floor & _ & -> & _ & Cap & _).
exists reg,floor;split;[|lia].
lazymatch type of More with follows_route _ _ ?st _ _=>set(cv:=st) in More end.
rewrite(lexical_slot _ _ _ _ (strlit "intrinsic") cv s validation_tail_checks (proj2 validation_budget_checked) (eq_trans(evaluate_code_invariant _ _ _ _ B) Cp) More).
unfold cv;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz774.

Module Qz775.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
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
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Local Opaque guestAst guest_table evaluate.
Import Qz3e6 Qz3e7 Qz3e5 Qze1.
Import Qz460 Qz4a6.
Definition root_constructor_mark(p:prog 64):=match p with DecCall k One f [] _=>bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")|_=>false end.
End Qz775.

Module Qz776.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.

Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz31b Qz771 Qz772 Qzf6 Qz773 Qz774 Qz4a8.
Local Opaque guest_table guestAst evaluate route_body creation_body create_route.
Lemma lexical_clock {F} ds p(s:state 64 F) q t:follows_route ds p s q t -> clock t<=clock s.
Proof. intro R;exact(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ R)). Qed.
Lemma local_system_message_funded {F}(start last:state 64 F) msg:
code start=guest_table ->reached Qz1e.entry_call start system_route last ->has_word last(strlit "m")msg ->
(forall s,reached Qz1e.entry_call start system_constructor s ->clock last<=clock s ->mapped s /\guest_arenas s) ->
allocated_operand last msg /\gas_cell last msg 40=panSem.Word(n2w 30000000).
Proof.
intros C Site M Source;destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site) as(en & At & Steps).
destruct(Source en At (lexical_clock _ _ _ _ _ Steps)) as(Map & Arena);rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Fact:system_fact false entry m) by(split;[exact Mu|split;[exact W|split;[exact Region|discriminate]]]).
destruct(installed_system_fields entry last m Fact Rest) as(_ & Ml & R & G).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;specialize(G eq_refl);split;[apply region_funded;[exact R|unfold cell_nat;rewrite G;vm_compute;discriminate]|exact G].
Qed.
Lemma local_transaction_region_at_call {F}(start s:state 64 F) msg:mapped start ->
(forall en,reached Qz1e.entry_call start transaction_constructor en ->clock s<=clock en ->guest_arenas en) ->
reached Qz1e.entry_call start invoke_message s ->has_word s(strlit "m")msg ->allocated_region s msg.
Proof.
intros Map Source Site Msg;destruct(recover_route _ _ _ _ _ _ transaction_constructor_route (proj1 Map) Site) as(en & At & Steps).
pose proof(lexical_clock _ _ _ _ _ Steps) as Earlier.
assert(Me:mapped en) by(split;[exact(path_code _ _ (proj1 Map) _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(proj2 Map)]).
change(follows_route(binding_tail::tx_fields_steps)transaction_constructor en invoke_message s) in Steps.
destruct Steps as(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ transaction_constructor_route (proj1 Me) Edge) as(pc & ls & rt & val & z & Enter & B & ->).
destruct Enter as(vs & _ & L & _);assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L) as ->.
destruct(constructed_region (set_locals ls(dec_clock en)) z val (proj1 Me)(Source en At Earlier) B) as(m & -> & hp & fp & sp & Ptr & Ord & Below).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st) in Tail end.
assert(Mb:mapped bound) by exact(mapped_preserved _ _ _ _ B Me).
destruct priced_heap_prefix as(AC & HC & SC & LC).
pose proof(lexical_slot _ _ _ _ (strlit "m") bound s tx_fields_unique LC (proj1 Mb) Tail) as LocalM.
unfold has_word in Msg;rewrite LocalM in Msg;unfold bound in Msg;cbn [set_var set_locals locals] in Msg;rewrite FLOOKUP_UPDATE in Msg;injection Msg as ->.
pose proof(lexical_prefix _ _ _ _ _ bound s tx_fields_unique SC (proj1 Mb) Tail) as Path.
assert(Ab:guest_arenas bound) by(exists hp,fp,sp;split;[exact Ptr|exact Ord]).
destruct(caller_path_arenas _ _ _ _ _ _ tx_setup_arenas_sound Path AC Mb Ab) as(hp2 & fp2 & sp2 & P2 & O2).
destruct(before_mark_state _ _ _ _ _ Path) as(last & E & Same);change(evaluate(tx_before_message,bound)=(None,last)) in E.
set(low:=w2n msg+176).
assert(Low:allocated_through low (globals bound)) by(exists hp;split;[exact(proj1 Ptr)|change(low<=w2n hp<=scratchStart);unfold ordered_arenas in Ord;lia]).
destruct(credit_check_sound _ (unrelated_heap_floor low) _ (tx_heap_env_sound low) _ HC bound last None Mb Low E Logic.I) as(out & G & Limit).
pose proof(f_equal snd Same) as Gl;change(globals last=globals s) in Gl;rewrite Gl,(proj1 P2) in G;injection G as <-.
exists hp2,fp2,sp2;auto;unfold low in *;tauto.
Qed.


Lemma local_ordinary_caller_funding {F}(start last:state 64 F) msg:code start=guest_table ->
reached Qz1e.entry_call start (plain_route(strlit "process_message")) last ->
has_word last(strlit "msg")msg ->
(forall s ptr,clock last<=clock s ->reached Qz1e.entry_call start route_body s ->has_word s(strlit "msg")ptr ->allocated_operand s ptr) ->
message_operand last msg.
Proof.
intros C At Msg Source;destruct(recover_route _ _ _ _ _ _ ordinary_route_checked C At) as(entry & R & Steps).
pose proof(lexical_clock _ _ _ _ _ Steps) as Earlier.
change(follows_route(out_path++[seq_first;conditional_no])route_body entry (plain_route(strlit "process_message")) last) in Steps.
destruct(follows_app _ _ _ _ _ _ Steps) as(p & u & Prefix & Suffix).
pose proof(output_prefix_slot entry u p (path_code _ _ C _ _ R) Prefix) as eq_slot.
destruct eq_slot as(L & ->);apply ordinary_selector_state in Suffix;subst last.
assert(Me:has_word entry(strlit "msg")msg) by(unfold has_word;rewrite <-L;exact Msg).
destruct(output_prefix_funded entry u _ msg (path_code _ _ C _ _ R) Me (Source entry msg Earlier R Me) Prefix) as(_ & _ & Fund).
exact(allocated_message_operand _ _ Fund).
Qed.




Import Qz775 Qz45b.
Definition earlier_constructors {F}(start:state 64 F) threshold:=forall p s,
(p=system_constructor \/p=transaction_constructor) ->reached Qz1e.entry_call start p s ->
threshold<=clock s ->guest_arenas s.
End Qz776.

Module Qz777.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz776 Qz4fb.
Import Qz1c.
Fixpoint message_field_writes(p:prog 64):bool:=match p with
| Seq a b=>message_field_writes a &&message_field_writes b
| panLang.Skip=>true
| Store(Op asm.Add[Var Local key;Const off]) _=>bool_decide(key=strlit "m") && (w2n off <? 176)
|_=>false end.
End Qz777.

Module Qz778.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qz150 Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Definition address_record_expr:=Op asm.Add[panLang.Load One(increment(strlit "tx")(n2w 208));
Panop Mul[Var Local warm_index;panLang.Const(n2w 24)]]:exp 64.
Definition address_row_body:=match listed_address_loop with While _ row=>row|_=>panLang.Skip end.
Definition address_count_bump:=panLang.Assign Local(strlit "nkeys")(Op asm.Add[Var Local(strlit "nkeys");panLang.Load One(increment(strlit "acc")(n2w 16))]):prog 64.
Example address_row_code:address_row_body=Dec(strlit "acc") One address_record_expr
(Seq listed_address_store(Seq address_count_bump bump_index)).
Proof. reflexivity. Qed.
Definition decoded_address_inputs {F}(s:state 64 F)(tx records array tab:word 64)(count:N):=
memory s (tx+n2w 208)%w=panSem.Word records /\ w2n(tx+n2w 208)%w+8<=w2n array /\
forall j,j<count ->let row:=indexed_word records(n2w j)24 in
w2n row+8<=w2n array /\exists k,memory s row=panSem.Word k /\w2n k+27<=w2n tab.
Lemma decoded_address_frame {F}(s t:state 64 F) tx records array tab n:
decoded_address_inputs s tx records array tab n ->
(forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->
decoded_address_inputs t tx records array tab n.
Proof.
intros(V & Low & Rows) Keep;split;[rewrite Keep by exact Low;exact V|split;[exact Low|]].
intros j J;destruct(Rows j J) as(B & k & K & L);split;[exact B|exists k;rewrite Keep by exact B;auto].
Qed.
Lemma address_record_selected {F}(s:state 64 F) tx records j v:
has_word s(strlit "tx")tx ->has_word s warm_index(n2w j) ->
memory s(tx+n2w 208)%w=panSem.Word records ->eval s address_record_expr=Some v ->
v=ValWord(indexed_word records(n2w j)24).
Proof.
intros T I Cell V;destruct(addition_inputs s _ _ _ V) as(p & q & L & Scale & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval s _ _ _ T) L) as W;rewrite Cell in W;injection W as <-.
cbn [eval extra.OPT_MMAP] in Scale;rewrite I in Scale;change(Some(ValWord(n2w j*n2w 24)%w)=Some(ValWord q)) in Scale;injection Scale as <-;reflexivity.
Qed.
Theorem address_row_copies {F}(s t:state 64 F) tx records array tab n j:
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
decoded_address_inputs s tx records array tab n ->bounded_address_array s tab array (j+1) ->
j<n ->w2n array+(n+1)*8<=w2n tab ->
evaluate(address_row_body,s)=(None,t) ->
decoded_address_inputs t tx records array tab n /\bounded_address_array t tab array(j+2) /\
has_word t warm_index(n2w(j+1)).
Proof.
intros T A I Rows Old J Room Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(address_record_selected s tx records j v T I C V) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body) as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail) as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump) as(w & _ & ->);destruct(assignment_state _ _ _ _ Next) as(w2 & _ & ->).
pose proof(All j J) as(_ & key & Cell & KeyLow).
assert(Ae:has_word en(strlit "al_addrs")array) by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Re:has_word en(strlit "acc")(indexed_word records(n2w j)24)) by apply bind_same.
pose proof(listed_address_initialized en u tab array j _ key Ae Ie Re Cell ltac:(lia) KeyLow Old Put) as Extended.
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval en _ _ (n2w 0) Re) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put) as(_ & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite array_slot_number in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(decoded_address_frame s u tx records array tab n (conj C(conj Low All)) Below)|split;[exact Extended|]].
pose proof(nested_stride_sound warm_index address_row_body 1 eq_refl s _ I) as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
End Qz778.

Module Qz779.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Qz778 Qz42.
Definition listed_address_guard:=Cmp asm.Less(Var Local warm_index)(Var Local(strlit "nal")):exp 64.
Lemma listed_address_test {F}(s:state 64 F) j n:w2n(n2w j:word 64)=j ->w2n(n2w n:word 64)=n ->
j<=n ->n<INT_MIN 64 ->has_word s warm_index(n2w j) ->has_word s(strlit "nal")(n2w n) ->
eval s listed_address_guard=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros J Nn Le Small I Nl;cbn [eval listed_address_guard];rewrite I,Nl;cbn [ValWord word_cmp].
rewrite word_lt_Zs;unfold Zs;rewrite J,Nn;destruct (N.leb_spec (INT_MIN 64) j);[lia|];destruct(N.leb_spec (INT_MIN 64) n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
End Qz779.

Module Qz77a.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413.
Lemma wrapped_sponge_guard {F}(s:state 64 F) n i:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->n<dimword 64 ->
eval s(fst(fst hash_parts))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Fit;change(eval s(Cmp NotLower (local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn [eval];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w;cbn [word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n ((i+136)mod dimword 64)),(N.leb_spec ((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem wrapped_sponge_blocks {F} base n:forall (s t:state 64 F) i,
code s=guest_table ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(full_block_loop,s)=(None,t) ->
exists stop,has_word t(strlit "i")(n2w stop) /\stop<=n /\n-stop<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intro s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t i C Nw I B Le Fit E;unfold full_block_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(wrapped_sponge_guard s n i Nw I Fit) in E;destruct(N.leb_spec ((i+136)mod dimword 64)n) as[More|Done].
2:{ injection E as <-;exists i;split;[exact I|split;[exact Le|split;[|auto]]].
destruct(N.lt_ge_cases(i+136)(dimword 64));[rewrite N.mod_small in Done by lia;lia|lia]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0) eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(ordinary_or_raise_sound hash_step eq_refl _ _ _ Body) as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";hash_ptr])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u)) in Body.
destruct(seq_done _ _ _ _ Body) as (v & Call & Next).
pose proof(discard_call_locals _ _ _ _ Call) as Lv.
assert(Iv:has_word v(strlit "i")(n2w i)) by (unfold has_word;rewrite Lv;exact I).
pose proof(evaluate_clock _ _ _ _ Body) as Dec.
destruct(assignment_state _ _ _ _ Next) as (w & V & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136))) v) in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:has_word next(strlit "i")(n2w(i+136))) by (unfold next,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(j:=(i+136)mod dimword 64).
assert(Cast:(n2w j:word 64)=n2w(i+136)) by(unfold j;pose proof(n2w_w2n(n2w(i+136):word 64)) as R;rewrite w2n_n2w in R;exact R).
rewrite <-Cast in Inext;apply N.eqb_neq in Tick;change(clock next<=clock s-1) in Dec.
destruct(IH(clock next) ltac:(lia) next eq_refl t j (eq_trans(evaluate_code_invariant _ _ _ _ Body) C)
ltac:(unfold has_word;rewrite Names by discriminate;exact Nw) Inext ltac:(unfold has_word;rewrite Names by discriminate;exact B) More Fit E)
as(k & Id & Bound & Small & Later & Keep).
exists k;split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(sponge_call_frame (dec_clock s) v (local_arg "stp") hash_ptr base C B Call frame D Own).
Qed.
End Qz77a.

Module Qz77b.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz380 Qz378 Qz4a Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz2e Qz1c Qz7 Qz42 Qz8c Qz50 Qz51 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6 Qze0 Qz18.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz412 Qz2f Qz8f Qz365 Qz6.
Import Qz413 Qzfd Qz9d Qz170 Qz1c5.
Import Qz414 Qz1bf Qz1c1 Qz1c0 ProtectedGlobal Qz2b5 Qz9c Qz8c Qz51 Qz4a.
Import alignment.
Import Qz416 Qz67.
Import Qz417 Qz5.
Import Qz418 Qz77a.
Lemma word_length_hash_index {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_index_scope,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Body & ->).
set(entry:=set_var (strlit "i")(ValWord(n2w 0)) s) in *.
destruct(seq_return_after full_block_loop remainder_body entry last ret (fun a b v R=>ordinary_or_raise_sound full_block_loop eq_refl a b _ R) Body) as (u & Loop & Tail).
assert(S:has_word entry(strlit "stp")st) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:has_word entry(strlit "n")(n2w n)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(wrapped_sponge_blocks st n entry u 0 C Ns Z S ltac:(lia) Fit Loop) as (stop & Idx & Le & Small & Other & W).
pose proof(full_globals_sound (strlit "keccak_pad") _ (@preserves_key_sound F _ 6) full_block_loop eq_refl entry u None C Loop) as Gu.
refine(hash_remainder_frame u last st pad out n _ ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop) C) (eq_trans Gu Pad) _ _ _ Idx Le ltac:(lia) Small Al Rs Rp Ro Tail frame P _).
- unfold has_word;rewrite Other by discriminate;exact S.
- unfold has_word;rewrite Other by discriminate;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Other by discriminate;exact Ns.
- exact(W frame (lane_separation frame st Rs (proj1 P)) Own).
Qed.
Theorem word_length_hash_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with (Dec (strlit "stp") One (Var Global (strlit "keccak_st")) (Seq keccak_state_clear hash_index_scope)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (value & last & V & Body & ->).
cbn [eval] in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s) in *.
destruct(returning_sequence keccak_state_clear _ entry last ret eq_refl Body) as (u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st)) by (unfold entry;cbn [eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_call_range entry u (local_arg "stp") 200 st C S eq_refl eq_refl As Rs Clear) as (Gu & W).
pose proof(discard_call_locals _ _ _ _ Clear) as Lu.
refine(word_length_hash_index u last st pad out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear) C) _ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold has_word;rewrite Lu;exact S.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(frame_byte_range entry u _ _ W frame (proj1 P) Own).
Qed.

Lemma hash_call_word_length {F} (s t:state 64 F) src len dst st pad out n:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Out,Nw in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(word_length_hash_frame entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own) end.
all:unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma hash_call_length_operand {F}(s t:state 64 F) src len dst:
code s=guest_table ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
exists w,eval s len=Some(ValWord w).
Proof.
intros C Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval s src) as[x|] in Args;[|discriminate Args].
destruct(eval s len) as[y|] eqn:L in Args;[|discriminate Args];destruct(eval s dst) as[z|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:OK in Look;[|discriminate Look].
apply Bool.andb_true_iff in OK as[_ Shapes];apply bool_decide_spec in Shapes;inversion Shapes as[|? ? ? ? _ Rest];subst.
inversion Rest as[|? ? ? ? Sy _];subst;destruct y as[[w]| |];try discriminate Sy;exists w;exact L.
Qed.
End Qz77b.

Module Qz77c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qz150 Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Qz778 Qz779 Qz3b8 Qz81 Qz150.
Import Qz378 Qz414 Qz416 Qz41b Qz41a Qz76f Qz4a6.
Import alignment.
Import Qz77b.
Definition address_array_assertion (array bound:word 64) (n:N):heap_assertion.
Proof.
refine {|cells:=fun cell=>exists j,j<n /\cell=indexed_word array(n2w j)8;
holds:=fun mem=>forall j,j<n ->let slot:=indexed_word array(n2w j)8 in
w2n slot+8<=w2n bound /\exists k,mem slot=panSem.Word k /\w2n k+27<=w2n bound|}.
intros mem next Same Old j J;destruct(Old j J) as(Low & k & W & K);split;[exact Low|exists k;rewrite Same;[auto|exists j;auto]].
Defined.
End Qz77c.

Module Qz77d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz8c Qz41 Qz1c5 Qzd4 Qz313 Qz50 Qz42 Qz5bc Qz601 Qz606 Qze3 Qz5 Qz3b6 Qz8f Qz81 Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz76e Qz4a Qz15a Qz68 Qz51 Qz67 Qz3a.
Import Qz76f Qz40 Qz1c Qz64 Qz5c Qz150 Qze0 Qz26 Qz5f3 Qz173 Qze6.
Import panProps.
Import Qz778 Qz779 Qz3b8 Qz81 Qz150.
Definition after_listed_rows:=match find_binding(strlit "al_keys")tx_body with Some b=>b|_=>panLang.Skip end.
Definition address_output_builder:=match find_binding(strlit "al_addrs")tx_body with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition address_copy_path:=[seq_second;declaration_tail;declaration_tail;seq_second].
Example address_builder_code:address_output_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_listed_rows))).
Proof. reflexivity. Qed.
End Qz77d.

Module Qz77e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz1c Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.






Definition message_allocation_mark:=path_mark transaction_to_message transaction_route_mark.








Fixpoint write_receipt_fields(fs:list(N*exp 64)):prog 64:=match fs with
|[]=>Seq panLang.Skip panLang.Skip|(off,e)::tail=>Seq(Store(increment(strlit "te")(n2w off))e)(write_receipt_fields tail) end.
End Qz77e.

Module Qz77f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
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
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>
bool_decide(f=strlit "alloc") && List.existsb(fun name=>bool_decide(name=k))(map strlit ["al_addrs";"al_keys";"txh"])|_=>false end.
Example early_array_exclusion:forallb(excluded_entry transaction_array_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site transaction_array_mark early_calls a=true ->transaction_array_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.


Example array_writers_exclusion:forallb(excluded_entry transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz77f.
