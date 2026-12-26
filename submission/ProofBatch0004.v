From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0002 ProofBatch0003.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast GasLimit ByteCodec HostMemory.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require BitmapImageFacts SourceMemoryInstallation.
From Galette.HOL.src.list.src.list Require extra.

Module Qz80.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.
Lemma pack_lanes lo hi bits : lo<2^bits ->
N.lor lo (hi*2^bits)=lo+hi*2^bits.
Proof.
intro Bound;assert (Clear:N.land lo (hi*2^bits)=0).
{ apply N.bits_inj;intro i;rewrite N.land_spec,N.bits_0.
destruct (N.lt_ge_cases i bits).
- rewrite <-N.shiftl_mul_pow2,N.shiftl_spec_low by lia;apply andb_false_r.
- assert (Z:N.testbit lo i=false) by (apply N.testbit_false;rewrite N.div_small by (eapply N.lt_le_trans;[exact Bound|apply N.pow_le_mono_r;lia]);reflexivity);rewrite Z;reflexivity. }
rewrite N.add_nocarry_lxor,N.lxor_lor by exact Clear;reflexivity.
Qed.
Lemma pack_words lo hi bits :
lo<2^bits -> bits<64 -> hi*2^bits<dimword 64 ->
word_or (n2w lo:word 64) (word_lsl (n2w hi) bits)=n2w(lo+hi*2^bits).
Proof.
intros Low Bits Fits;rewrite word_lsl_n2w;change (dimindex 64-1) with 63.
destruct (N.ltb_spec 63 bits);[lia|];unfold word_or;rewrite !w2n_n2w.
assert (L:lo<dimword 64) by (change (lo<2^64);eapply N.lt_le_trans;[exact Low|apply N.pow_le_mono_r;lia]).
rewrite (N.mod_small lo _ L),(N.mod_small _ _ Fits),pack_lanes by exact Low;reflexivity.
Qed.
End Qz80.

Module Qz81.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Import Qz42 Qz64.
Import option.
Import Qz65 Qz51 Qz52.
Import Qz44 Qz66 Qz6c Qz6b Qz6e.
Import Qz6f Qz41 Qz48 Qz47.
Import SourceSemantics Parameters.
Import Qz4e Qz4d Qz4c Qz49 Qz5f Qz4a.
Import Qz58 Qz63.
Import GasLimit.

Import list.
Import Qz7f.

Definition pack_lanes:=Qz80.pack_lanes.
Definition pack_words:=Qz80.pack_words.
Definition octet_at (offsets:list N) : exp 64 :=
LoadByte(Op Add (Var Local (strlit "p")::List.map (fun n=>Const(n2w n)) offsets)).
Definition shifted_byte offsets shift := panLang.Shift ast.Lsl (octet_at offsets) (Const(n2w shift)).
Definition four_lanes offsets : list(exp 64) := [octet_at offsets;shifted_byte (offsets++[1]) 8;
shifted_byte (offsets++[2]) 16;shifted_byte (offsets++[3]) 24].
Definition gas_expression : exp 64 := Op Or (four_lanes [412]++
[panLang.Shift ast.Lsl (Op Or (four_lanes [412;4])) (Const(n2w 32))]).
Fixpoint payload_field (p:prog 64) : option (exp 64) :=
match p with
| Store (Op Add [Var Local key;Const off]) e =>if bool_decide(key=strlit "pl" /\ off=n2w 88) then Some e else None
| Seq a b|If _ a b=>match payload_field a with Some x=>Some x|None=>payload_field b end
| Dec _ _ _ q|DecCall _ _ _ _ q=>payload_field q|_=>None end.



Fixpoint word_operands {F} (s:state 64 F) es ws :=
match es,ws with [],[]=>True | e::es',w::ws'=>eval s e=Some(ValWord w) /\ word_operands s es' ws'|_,_=>False end.
Lemma eval_word_op {F} (s:state 64 F) op es ws w :
word_operands s es ws -> wordLang.word_op op ws=Some w -> eval s (Op op es)=Some(ValWord w).
Proof.
intros H OpW;assert (Args:extra.OPT_MMAP (eval s) es=Some(List.map ValWord ws)).
{ clear OpW;revert ws H;induction es as [|e es IH];intros [|x xs] H;cbn [word_operands] in H;try contradiction;[reflexivity|].
cbn [extra.OPT_MMAP];rewrite (proj1 H),(IH _ (proj2 H));reflexivity. }
cbn [eval];rewrite Args.
assert (OK:EVERY (fun x:panSem.v 64=>match x with panSem.Val(panSem.Word _)=>true|_=>false end) (List.map ValWord ws)=true)
by (clear H OpW Args;induction ws;cbn;auto).
rewrite OK.
assert (Same:List.map (fun x:panSem.v 64=>match x with panSem.Val(panSem.Word n)=>n|_=>ARB end) (List.map ValWord ws)=ws)
by (clear H OpW Args OK;induction ws;cbn;congruence).
rewrite Same,OpW;reflexivity.
Qed.
Lemma eval_shift {F} (s:state 64 F) e w k : k<64 -> eval s e=Some(ValWord w) ->
eval s (panLang.Shift ast.Lsl e (Const(n2w k)))=Some(ValWord(word_lsl w k)).
Proof.
intros K E;cbn [eval];rewrite E;cbn [ValWord];unfold wordLang.word_sh;rewrite w2n_n2w,N.mod_small by (change (k<18446744073709551616);lia).
change (dimindex 64) with 64;destruct (N.leb_spec 64 k);[lia|];rewrite Bool.andb_false_r;reflexivity.
Qed.
Definition field_offset (offsets:list N) := fold_right N.add 0 offsets.



Definition four_values (input:InputBlob) at0 : list(word 64) :=
[n2w(byte input at0);word_lsl(n2w(byte input (at0+1))) 8;
word_lsl(n2w(byte input (at0+2))) 16;word_lsl(n2w(byte input (at0+3))) 24].
Lemma byte_bound input i : byte input i<256.
Proof. exact (w2n_lt (nthN i input (n2w 0:word8))). Qed.
Lemma le32_bound input i : le32 input i<4294967296.
Proof. unfold le32;pose proof (byte_bound input i);pose proof (byte_bound input (i+1));pose proof (byte_bound input (i+2));pose proof (byte_bound input (i+3));lia. Qed.
Lemma four_pack input i : FOLDR word_or (n2w 0) (four_values input i)=n2w(le32 input i).
Proof.
pose proof (byte_bound input i);pose proof (byte_bound input (i+1));pose proof (byte_bound input (i+2));pose proof (byte_bound input (i+3)).
cbn [four_values FOLDR];rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _)))));repeat rewrite <-WORD_OR_ASSOC.
Ltac pack k := rewrite (pack_words _ _ k) by (change (dimword 64) with 18446744073709551616 in *;cbn [N.pow];lia).
pack 8;pack 16;pack 24;reflexivity.
Qed.





Definition payload_start (input:InputBlob) :=
let requestStart:=2+le32 input 2 in requestStart+le32 input requestStart.
End Qz81.

Module Qz82.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Import Qz42 Qz64.
Import option.
Import Qz65 Qz51 Qz52.
Import Qz44 Qz66 Qz6c Qz6b Qz6e.
Import Qz6f Qz41 Qz48 Qz47.
Import SourceSemantics Parameters.
Import Qz4e Qz4d Qz4c Qz49 Qz5f Qz4a.
Import Qz58 Qz63.
Import GasLimit.

Import list.
Import Qz7f.
Import Qz81.
Definition octet_from (key:decname) k : exp 64 :=
LoadByte(if k=?0 then Var Local key else Op Add [Var Local key;Const(n2w k)]).
Definition offset_expression key := Op Or [octet_from key 0;
panLang.Shift ast.Lsl (octet_from key 1) (Const(n2w 8));
panLang.Shift ast.Lsl (octet_from key 2) (Const(n2w 16));
panLang.Shift ast.Lsl (octet_from key 3) (Const(n2w 24))].
Fixpoint source_site (select:prog 64->option(exp 64)) p :=
match select p with Some e=>Some e|None=>
match p with Seq a b|If _ a b=>match source_site select a with Some x=>Some x|None=>source_site select b end
| Dec _ _ _ q|DecCall _ _ _ _ q=>source_site select q|_=>None end end.
Definition assigned_value (key:decname) (p:prog 64) :=
match p with Assign Local k e|Dec k _ e _=>if bool_decide (k=key) then Some e else None|_=>None end.












Definition input_window {F} (s:state 64 F) base input start count :=
forall k,k<count -> mem_load_byte (memory s) (memaddrs s) (be s) (base+n2w k)%w=
Some(nthN (start+k) input (n2w 0)).
Lemma eval_offset {F} (s:state 64 F) key base input start :
has_word s key base -> input_window s base input start 4 ->
eval s (offset_expression key)=Some(ValWord(n2w(le32 input start))).
Proof.
intros P Bytes;assert (Get:forall k,k<4 -> eval s (octet_from key k)=Some(ValWord(n2w(byte input (start+k))))).
{ intros k K;unfold octet_from;destruct (N.eqb_spec k 0) as [->|NZ].
- cbn [eval];rewrite P;cbn [ValWord];pose proof (Bytes 0 K) as B;rewrite (proj1 WORD_ADD_0) in B;rewrite B;reflexivity.
- remember (Op Add [Var Local key;Const(n2w k)]:exp 64) as a.
assert (A:eval s a=Some(ValWord(base+n2w k)%w)) by (subst a;apply increment_eval,P).
cbn [eval];rewrite A;cbn [ValWord];rewrite Bytes by exact K;reflexivity. }
unfold offset_expression;apply (eval_word_op _ _ _ (four_values input start));[|cbn [wordLang.word_op];rewrite four_pack;reflexivity].
cbn [four_values word_operands];repeat split.
all: try (pose proof (Get 0 ltac:(lia)) as Zero;rewrite N.add_0_r in Zero;exact Zero).
all: apply eval_shift;[lia|apply Get;lia].
Qed.

Lemma input_subwindow {F} (s:state 64 F) base input start count offset n :
input_window s base input start count -> offset+n<=count ->
input_window s (base+n2w offset)%w input (start+offset) n.
Proof. intros All Fit k K;rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-N.add_assoc;apply All;lia. Qed.
Definition request_start input:=2+le32 input 2.
Lemma payload_start_eq input : payload_start input=request_start input+le32 input (request_start input).
Proof. reflexivity. Qed.
End Qz82.

Module Qz83.
Import Base Classical.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import panLang.
Import panSem panProps.
Import ByteCodec HostMemory GasLimit.
Import Parameters SourceSemantics.

Open Scope N_scope.

Lemma host_le_bytes_word (w:word 64):leBytes w=word_to_bytes w false.
Proof.
change(word_to_bytes w false) with (List.map(fun i=>get_byte(n2w i)w false)[0;1;2;3;4;5;6;7]).
unfold leBytes;change(COUNT_LIST 8) with [0;1;2;3;4;5;6;7].
cbn [MAP List.map];unfold get_byte,w2w;rewrite !w2n_lsr.

assert(Z:forall x,(n2w (x mod 256):word8)=n2w x) by (intro x;exact(@n2w_mod 8 x)).
rewrite !Z;reflexivity.
Qed.
Lemma read_length_bytes input:
readHost (guestHostMemory input) (MAP(fun i=>(n2w(inputStart+8)+n2w i:word 64)%w)(COUNT_LIST 8))=
Some(leBytes(n2w(LENGTH input))).
Proof. reflexivity. Qed.
Lemma shared_length_read input:sharedOracle MappedRead (guestHostMemory input) [n2w 0]
(word_to_bytes (n2w(inputStart+8):word 64) false)=Oracle_return (guestHostMemory input)(leBytes(n2w(LENGTH input))).
Proof. unfold sharedOracle;change(wordOfLeBytes(word_to_bytes (n2w(inputStart+8):word 64) false)) with (n2w(inputStart+8):word 64);change(sharedWidth [n2w 0]) with 8;rewrite read_length_bytes;rewrite app_nil_r;reflexivity. Qed.
Theorem host_length_load input vk name (s:state 64 HostMemory):
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s (n2w(inputStart+8)) ->
let addr:word 64:=n2w(inputStart+8) in let bytes:=leBytes(n2w(LENGTH input)) in
exists t,sh_mem_load vk name addr 0 s=(None,t) /\
t=set_ffi(mk_ffi_state sourceOracle (guestHostMemory input)
(io_events(panSem.ffi s)++[IO_event(SharedMem MappedRead)[n2w 0](ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk name (ValWord(n2w(LENGTH input))) s).
Proof.
intros O H Shared addr bytes;unfold sh_mem_load;cbn [N.eqb].
destruct(classical_dec _) as [|Bad];[|contradiction].
unfold call_FFI;rewrite O,H;cbn [sourceOracle];unfold addr;rewrite shared_length_read.
match goal with |-context[negb ?b]=>replace b with false by reflexivity end.
unfold bytes;eexists;split;[reflexivity|];rewrite !host_le_bytes_word;rewrite word_to_bytes_word_of_bytes_64;reflexivity.
Qed.
End Qz83.

Module Qz84.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Import Qz42 Qz64.
Import option.
Import Qz65 Qz51 Qz52.
Import Qz44 Qz66 Qz6c Qz6b Qz6e.
Import Qz6f Qz41 Qz48 Qz47.
Import SourceSemantics Parameters.
Import Qz4e Qz4d Qz4c Qz49 Qz5f Qz4a.
Import Qz58 Qz63.
Import GasLimit.

Import list.
Import Qz7f.
Import Qz81.
Import rich_list.
Import HostMemory ByteCodec.
Import BitmapImageFacts SourceMemoryInstallation.
Import Qz82.
Lemma zero_padding n k : nthN k (REPLICATE n (n2w 0:word8)) (n2w 0)=n2w 0.
Proof. rewrite nthN_eq_nth;generalize (N.to_nat k);induction n using N.peano_ind;intros [|j];rewrite ?(proj1 (REPLICATE_thm _ _)),?(proj2 (REPLICATE_thm _ _));cbn;auto.
Qed.
Lemma host_input_index input k : nthN (16+k) (hostInputBytes input) (n2w 0)=nthN k input (n2w 0).
Proof.
unfold hostInputBytes.
assert (Z:LENGTH (REPLICATE 8 (n2w 0:word8))=8) by reflexivity.
assert (L:LENGTH (leBytes(n2w(LENGTH input)))=8) by reflexivity.
rewrite nthN_append_right by (rewrite Z;lia);rewrite Z.
rewrite nthN_append_right by (rewrite L;lia);rewrite L.
replace (16+k-8-8) with k by lia.
destruct (N.lt_ge_cases k (LENGTH input)) as [Inside|Beyond].
- apply nthN_append_left,Inside.
- rewrite nthN_append_right by exact Beyond;rewrite zero_padding,nthN_eq_nth;symmetry;apply nth_overflow;rewrite LENGTH_length in Beyond;lia.
Qed.

Lemma host_input_byte_at input k : inputStart+16+k<inputEnd ->
guestHostMemory input (n2w(inputStart+16+k))=Some(nthN k input (n2w 0)).
Proof.
intro Bound;unfold guestHostMemory;rewrite w2n_n2w,N.mod_small by (unfold inputEnd,inputSize,inputStart in *;change (1073741824+16+k<18446744073709551616);lia).
assert (Inside:((inputStart<=?inputStart+16+k) && (inputStart+16+k<?inputEnd))%bool=true) by (apply Bool.andb_true_iff;split;[apply N.leb_le|apply N.ltb_lt];lia).
rewrite Inside;replace (inputStart+16+k-inputStart) with (16+k) by lia;rewrite host_input_index;reflexivity.
Qed.
Definition host_copy {F} (s:state 64 F) base input bytes :=
forall k,k<bytes -> mem_load_byte (memory s) (memaddrs s) (be s) (base+n2w k)%w=
guestHostMemory input (n2w(inputStart+16+k)).



Definition host_octets input k offsets := List.map (fun j=>nthN (k+j) input (n2w 0:word8)) offsets.
Lemma read_input_offsets input k offsets :
List.Forall (fun j=>inputStart+16+k+j<inputEnd) offsets ->
readHost (guestHostMemory input)
(List.map (fun j=>(n2w(inputStart+16+k)+n2w j:word 64)%w) offsets)=Some(host_octets input k offsets).
Proof.
intro In;induction In as [|j offsets Bound _ IH];[reflexivity|].
cbn [List.map readHost host_octets] in *;rewrite word_add_n2w.
replace (inputStart+16+k+j) with (inputStart+16+(k+j)) by lia.
rewrite host_input_byte_at by lia;rewrite IH;reflexivity.
Qed.
Theorem shared_input_word input k configuration bytes :
sharedWidth configuration=8 -> wordOfLeBytes bytes=n2w(inputStart+16+k) ->
LENGTH bytes=8 -> inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead (guestHostMemory input) configuration bytes=
ffi.Oracle_return (guestHostMemory input) (host_octets input k (COUNT_LIST 8)).
Proof.
intros Width Address Size Room;unfold sharedOracle;rewrite Width,Address,Size.
rewrite read_input_offsets.
- change (REPLICATE (8-8) (n2w 0:word8)) with ([]:list word8);rewrite app_nil_r;reflexivity.
- change (List.Forall (fun j=>inputStart+16+k+j<inputEnd) [0;1;2;3;4;5;6;7]);repeat constructor;lia.
Qed.
End Qz84.

Module Qz85.
Import Base.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import ByteCodec HostMemory.
Import Parameters SourceSemantics.
Import panLang.
Import panSem.
Import Classical.
Import Qz84.
Open Scope N_scope.

Lemma encoded_address_roundtrip (addr : word 64) :
wordOfLeBytes (word_to_bytes addr false) = addr.
Proof.
change (word_to_bytes addr false) with
(List.map (fun i=>get_byte (n2w i) addr false) [0;1;2;3;4;5;6;7]).
cbn [List.map].
unfold wordOfLeBytes; cbn [fold_right];unfold get_byte,w2w;
rewrite !w2n_n2w,!w2n_lsr.
change (dimword 8) with 256.
repeat match goal with
| |- context [2 ^ byte_index ?j false] =>
let d:=eval vm_compute in (2 ^ byte_index j false) in
change (2 ^ byte_index j false) with d
end.
transitivity (n2w (w2n addr):word 64);[f_equal|apply n2w_w2n].
set (x:=w2n addr).
assert (bound:x<18446744073709551616) by exact (w2n_lt addr).
assert (digits:forall i, x/(256^i) = 256*(x/(256^(i+1)))+(x/(256^i)) mod 256).
{ intro i;rewrite N.pow_add_r,N.pow_1_r, <- N.Div0.div_div.
apply N.div_mod;discriminate. }
assert (top:x/18446744073709551616=0) by (apply N.div_small;exact bound).
Ltac digit x digits top i :=
let D:=fresh "D" in pose proof (digits i) as D;
let lo:=eval vm_compute in (256^i) in
let hi:=eval vm_compute in (256^(i+1)) in
change (x/lo=256*(x/hi)+(x/lo) mod 256) in D;
rewrite (N.mul_comm 256) in D;try rewrite top in D;rewrite <-D.
let step i := digit x digits top i in
step 7;step 6;step 5;step 4;step 3;step 2;step 1;step 0.
now rewrite N.div_1_r.
Qed.

Corollary serialized_shared_input_word input k configuration :
sharedWidth configuration=8 -> inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead (guestHostMemory input) configuration
(word_to_bytes (n2w(inputStart+16+k):word 64) false)=
ffi.Oracle_return (guestHostMemory input) (host_octets input k (COUNT_LIST 8)).
Proof.
intros Width Room;apply shared_input_word;try assumption.
- apply encoded_address_roundtrip.
- reflexivity.
Qed.

(** The shared load in the input-copy loop reads a complete word. Earlier
    reads may already have appended events to the source trace. *)
Theorem input_word_load input k vk v (s : state 64 HostMemory) :
let addr := (n2w(inputStart+16+k):word 64) in
let bytes := host_octets input k (COUNT_LIST 8) in
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s addr -> inputStart+16+k+8<=inputEnd ->
exists t, sh_mem_load vk v addr 0 s=(None,t) /\
t=set_ffi (mk_ffi_state sourceOracle (guestHostMemory input)
(io_events (panSem.ffi s)++[IO_event (SharedMem MappedRead) [n2w 0]
(ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk v (ValWord(word_of_bytes false (n2w 0) bytes)) s).
Proof.
intros addr bytes Oracle Host Mapped Room;unfold sh_mem_load;cbn [N.eqb].
destruct (classical_dec _) as [|Bad];[|contradiction].
unfold call_FFI;rewrite Oracle,Host;cbn [sourceOracle].
pose proof (serialized_shared_input_word input k [n2w 0] eq_refl Room) as Read.
fold addr in Read;rewrite Read.
match goal with |- context [negb ?b] => replace b with false by reflexivity end.
change (LENGTH (host_octets input k (COUNT_LIST 8))) with 8.
change (LENGTH (word_to_bytes addr false)) with 8.
eexists;split;reflexivity.
Qed.

Import finite_map.
Import string.
Import mlstring.
Import asm.
Import Qze Qz1b Qz1 Qz4c.

Lemma input_copy_iteration input k base old (s t:state 64 HostMemory) :
has_word s (strlit "i") (n2w k) -> has_word s (strlit "p") base ->
has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s (n2w(inputStart+16+k)) -> inputStart+16+k+8<=inputEnd ->
evaluate(copy_step,s)=(None,t) ->
let dst := (base+n2w k)%w in
memory t dst=Word (word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))) /\
(forall other, other<>dst -> memory t other=memory s other) /\
memaddrs t dst /\ ffi_state_ffi_state (panSem.ffi t)=guestHostMemory input /\
locals t=(locals s |+ (strlit "w",ValWord(word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8)))) |+ (strlit "i",ValWord(n2w(k+8)))).
Proof.
intros Idx Base Old Oracle Host Mapped Room Run dst.
destruct (seq_done _ _ _ _ Run) as (s1 & SharedRead & Rest).
destruct (seq_done _ _ _ _ Rest) as (s2 & Store & Next).
destruct (input_word_load input k Local (strlit "w") s Oracle Host Mapped Room)
as (loaded & Read & Structure).
rewrite evaluate_eqn in SharedRead;cbn [evaluate_body eval extra.OPT_MMAP lookup_kvar] in SharedRead.
rewrite Idx,Old in SharedRead.
change (sh_mem_load Local (strlit "w") (n2w 1073741840+(n2w k+n2w 0))%w 0 s=(None,s1)) in SharedRead.
rewrite (proj1 WORD_ADD_0),word_add_n2w in SharedRead.
change (sh_mem_load Local (strlit "w") (n2w(inputStart+16+k)) 0 s=(None,s1)) in SharedRead.
rewrite Read in SharedRead;apply (f_equal snd) in SharedRead;cbn [snd] in SharedRead;subst s1.

assert (D:eval loaded (Op Add [Var Local (strlit "p");Var Local (strlit "i")])=Some(ValWord dst)).
{ rewrite Structure;cbn [eval extra.OPT_MMAP set_ffi set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite Base,Idx;unfold dst;change (Some(ValWord(base+(n2w k+n2w 0))%w)=Some(ValWord(base+n2w k)%w)).
rewrite (proj1 WORD_ADD_0);reflexivity. }
assert (V:eval loaded (Var Local (strlit "w"))=Some(ValWord(word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))))).
{ rewrite Structure;cbn [eval set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct (stored_word _ _ _ _ _ _ D V Store) as (Dom & Written & Other).
assert (StoreState:exists m,s2=set_memory m loaded).
{ rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite D,V in Store;cbn [ValWord] in Store.
match type of Store with context [mem_stores ?a ?b ?c ?d]=>destruct (mem_stores a b c d) end;[injection Store as <-;eauto|discriminate Store]. }
destruct StoreState as (m & ->).
assert (Index:has_word (set_memory m loaded) (strlit "i") (n2w k)).
{ rewrite Structure;unfold has_word;cbn [set_memory set_ffi set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;exact Idx. }
pose proof (increment_eval _ _ _ (n2w 8) Index) as Inc.
rewrite evaluate_eqn in Next;cbn [evaluate_body] in Next.
unfold increment in Inc;rewrite Inc,word_add_n2w in Next;destruct (is_valid_value _ _ _ _);[|discriminate Next].
injection Next as <-;split;[exact Written|]. split;[rewrite Structure in Other;exact Other|].
split;[exact Dom|]. rewrite Structure;split;reflexivity.
Qed.
End Qz85.

Module Qz86.
Import Base Classical.
Import words byte alignment.
Import lemmas.
Import list rich_list.
Import GasLimit HostMemory.
Import Parameters.
Import panSem.
Import Qz84 Qz82 Qz1.
Import string.
Import mlstring.
Import Qz81.
Open Scope N_scope.

Lemma input_octet_lane input k j : j<8 ->
get_byte (n2w j) (word_of_bytes false (n2w 0:word 64)
(host_octets input k (COUNT_LIST 8))) false = nthN (k+j) input (n2w 0).
Proof.
intro J;rewrite get_byte_word_of_bytes_le by (change (8<=64 /\ j<8);lia).
assert (cases:j=0 \/ j=1 \/ j=2 \/ j=3 \/ j=4 \/ j=5 \/ j=6 \/ j=7) by lia.
repeat destruct cases as [->|cases];try subst j;reflexivity.
Qed.

Theorem copied_word_byte {F} (s:state 64 F) input k (dst:word 64) j :
aligned 3 dst=true -> memaddrs s dst -> be s=false -> j<8 ->
memory s dst=Word (word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))) ->
mem_load_byte (memory s) (memaddrs s) (be s) (dst+n2w j)%w=
Some(nthN (k+j) input (n2w 0)).
Proof.
intros Aligned Mapped Endian J Stored.
assert (Small:w2n (n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;change (j<18446744073709551616);lia).
assert (Base:byte_align (dst+n2w j)%w=dst).
{ apply (align_add_aligned 3);rewrite Small;auto. }
unfold mem_load_byte;rewrite Base,Stored,Endian.
destruct (classical_dec _) as [|Bad];[|contradiction].
rewrite <- (input_octet_lane input k j J);f_equal;unfold get_byte;f_equal;f_equal.
unfold byte_index,word_add;rewrite w2n_n2w,Small;change (8*((w2n dst+j) mod 18446744073709551616 mod 8)=8*(j mod 8)).
apply aligned_iff in Aligned;change (w2n dst mod 8=0) in Aligned.
pose proof (w2n_lt dst) as Bound;change (w2n dst<18446744073709551616) in Bound.
assert (Room:w2n dst+j<18446744073709551616) by lia.
rewrite (N.mod_small _ _ Room),N.Div0.add_mod,Aligned,N.add_0_l,N.Div0.mod_mod;reflexivity.
Qed.

Definition copied_input_words {F} (s:state 64 F) base input bytes :=
forall k, k mod 8=0 -> k<bytes ->
let dst:=(base+n2w k)%w in
aligned 3 dst=true /\ memaddrs s dst /\
memory s dst=Word (word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))).

Lemma copied_words_cover_input {F} (s:state 64 F) base input bytes :
copied_input_words s base input bytes -> be s=false ->
inputStart+16+bytes<=inputEnd -> host_copy s base input bytes.
Proof.
intros Words Endian Room i Inside.
set (k:=i/8*8);set (j:=i mod 8).
assert (Split:i=k+j) by (unfold k,j;pose proof (N.div_mod i 8 ltac:(discriminate));lia).
assert (Lane:j<8) by (apply N.mod_lt;discriminate).
destruct (Words k ltac:(unfold k;apply N.Div0.mod_mul) ltac:(lia)) as (Aligned & Mapped & Stored).
pose proof (copied_word_byte s input k (base+n2w k)%w j Aligned Mapped Endian Lane Stored) as Byte.
rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-Split in Byte.
rewrite Byte,host_input_byte_at by lia;reflexivity.
Qed.
End Qz86.

Module Qz87.
Import Base Classical.
Import words byte alignment.
Import rich_list.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ffi.
Import HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qz31 Qze Qz1 Qz85 Qz86 Qz84 Qz64 Qz81 Qz82.
Open Scope N_scope.

Definition copy_guard : exp 64 := Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "len")).
Lemma copy_guard_test {F} (s:state 64 F) k len :
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
k<dimword 64 -> len<dimword 64 ->
eval s copy_guard=Some(ValWord(if k<?len then n2w 1 else n2w 0)).
Proof.
intros I L K N;unfold copy_guard;cbn [eval];rewrite I,L;cbn [ValWord word_cmp].
rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by assumption;reflexivity.
Qed.

Lemma copy_step_no_break {F} (s t:state 64 F) : evaluate(copy_step,s)<>(Some panSem.Break,t).
Proof.
unfold copy_step,copy_tail,blob,Qz3.function_body;cbn [Ast.guestFn_input_blob body].
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
match goal with |- context [evaluate (?p,s)]=>rewrite (evaluate_eqn p s) end.
cbn [evaluate_body];unfold sh_mem_load;cbn [nb_op N.eqb].
destruct (eval s _) as [[[addr]| | ]|];try discriminate.
destruct (lookup_kvar _ _ _) as [[[w]| | ]|];try discriminate.
destruct (classical_dec _);try discriminate;destruct (call_FFI _ _ _ _);try discriminate.
apply Qz31.break_free_sound;reflexivity.
Qed.

Lemma extend_copy input base k (s t:state 64 HostMemory) :
k mod 8=0 -> k+8<dimword 64 ->
aligned 3 (base+n2w k)%w=true -> memaddrs t=memaddrs s ->
copied_input_words s base input k ->
memory t (base+n2w k)%w=Word(word_of_bytes false (n2w 0) (host_octets input k (rich_list.COUNT_LIST 8))) ->
(forall other,other<>(base+n2w k)%w -> memory t other=memory s other) ->
memaddrs t (base+n2w k)%w -> copied_input_words t base input (k+8).
Proof.
intros K Size A Dom Prev Written Other Valid j Al LT.
destruct (N.eq_dec j k) as [->|Diff];[repeat split;assumption|].
assert (Before:j<k) by lia.
destruct (Prev j Al Before) as (Align & In & Word).
split;[exact Align|]. split;[rewrite Dom;exact In|].
rewrite Other;[exact Word|]. intro Eq;apply Diff,(proj1 (offset_equal base j k ltac:(lia) ltac:(lia)));exact Eq.
Qed.

Theorem completed_copy_state input base len (s t:state 64 HostMemory) :
aligned 3 base=true -> inputStart+16+len<=inputEnd ->
forall k old, k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain -> copied_input_words s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) ->
has_word t (strlit "p") base /\ has_word t (strlit "len") (n2w len) /\ copied_input_words t base input len.
Proof.
intros Align Cap;change (1073741840+len<=1207959552) in Cap;revert s t.
enough (Loop:forall rem k, rem=len+7-k -> forall (s t:state 64 HostMemory) old,
k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain -> copied_input_words s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) -> has_word t (strlit "p") base /\ has_word t (strlit "len") (n2w len) /\ copied_input_words t base input len)
by (intros s t k old;exact (Loop _ k eq_refl s t old)).
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros k -> s t old K Range I L P W Oracle Host Shared Prev Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (Small:k+8<dimword 64) by (change (k+8<18446744073709551616);lia).
rewrite (copy_guard_test s k len I L ltac:(lia) ltac:(change (len<18446744073709551616);lia)) in Run.
destruct (N.ltb_spec k len) as [More|Done].
2:{ change (negb (bool_decide (n2w 0=(n2w 0:word 64)))) with false in Run.
injection Run as <-;split;[exact P|split;[exact L|]];intros j Al J;apply Prev;[assumption|lia]. }
change (negb (bool_decide (n2w 1=(n2w 0:word 64)))) with true in Run.
destruct (clock s=?0);[discriminate Run|].
destruct (evaluate(copy_step,dec_clock s)) as [[r|] mid] eqn:Step.
- destruct r;try discriminate Run.
+ exfalso;exact (copy_step_no_break _ _ Step).
+ exfalso;pose proof (counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock s) _ I) as Post.
rewrite Step in Post;exact Post.
- assert (Room:inputStart+16+k+8<=inputEnd) by (change (1073741840+k+8<=1207959552);lia).
assert (Mapped:sh_memaddrs s (n2w(inputStart+16+k))).
{ rewrite Shared;split.
- apply MOD_0_aligned;change ((1073741840+k) mod 8=0);lia.
- left;rewrite w2n_n2w,N.mod_small;change (1073741824<=1073741840+k<1207959552) ||
change (1073741840+k<18446744073709551616);lia. }
destruct (input_copy_iteration input k base old (dec_clock s) mid I P W Oracle Host Mapped Room Step)
as (Written & Others & Valid & Host' & Loc).
destruct (evaluate_invariants _ _ _ _ Step) as (Dom & Sh & _ & _ & _ & _ & _ & Oracle').
eapply (IH (len+7-(k+8)) ltac:(lia) (k+8) eq_refl mid t
(word_of_bytes false (n2w 0) (host_octets input k (rich_list.COUNT_LIST 8)))).
+ lia.
+ lia.
+ unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact L.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact P.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Oracle';exact Oracle.
+ exact Host'.
+ rewrite Sh;exact Shared.
+ eapply (extend_copy input base k (dec_clock s) mid);try eassumption.
apply (proj1 (aligned_add_sub_cor 3 base (n2w k) (conj Align (MOD_0_aligned k 3 K)))).
+ exact Run.
Qed.
End Qz87.

Module Qz88.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5c Qz5e Qz61 Qz1 Qz46 Qz4c Qz4d Qz1b Qz60.
Open Scope N_scope.

(** The resolver saves a hash in the top frame. Its tag, cursor and link
    determine the decoder rank and live in other words of the frame. *)
Lemma witness_metadata_store mem mem' lo hi top f fs offset :
0<offset<88 -> offset<>8 -> offset<>32 -> hi<=dimword 64 ->
witness_chain mem lo hi top (f::fs) ->
(forall a,a<>(top+n2w offset)%w -> mem' a=mem a) ->
witness_chain mem' lo hi top (f::fs).
Proof.
intros Range Kind Cursor Bound (NZ & L & U & Fields & prev & Link & Rest) Same.
assert (At:forall i,i<88 -> w2n (top+n2w i)%w=w2n top+i)
by (intros i I;apply frame_slot_offset;lia).
assert (Distinct:forall i,i<88 -> i<>offset -> (top+n2w i)%w<>(top+n2w offset)%w).
{ intros i I D E;apply (f_equal w2n) in E;rewrite !At in E by lia;lia. }
cbn [witness_chain];split;[exact NZ|split;[exact L|split;[exact U|split]]].
- destruct f;cbn [frame_fields] in *;rewrite Same by (apply Distinct;lia);[exact Fields|].
rewrite (Same (top+n2w 32)%w) by (apply Distinct;lia);exact Fields.
- exists prev;split.
+ rewrite Same;[exact Link|intro E;apply (f_equal w2n) in E;rewrite At in E by lia;lia].
+ apply (witness_chain_protected fs mem mem' (w2n top+88));try assumption;try lia.
intros a H;apply Same;intros ->;rewrite At in H by lia;lia.
Qed.

Definition resolve_tail := match snd witness_loop with
| If _ _ (If _ (Dec _ _ _ (DecCall _ _ _ _ tail)) _) =>tail
| _=>panLang.Skip end.
Definition resolve_mode (descend:bool) : N := if descend then 1 else 0.

Theorem resolved_witness_state {F} descend (s t:state 64 F) root data size hash lo hi f fs free :
has_word s top_key root ->
FLOOKUP (locals s) (strlit "r")=Some(panSem.RStruct
[ValWord(n2w(resolve_mode descend));ValWord data;ValWord size;ValWord hash]) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(resolve_tail,s)=(None,t) ->
has_word t top_key root /\ has_word t empty_mode (n2w(resolve_mode descend)) /\
(if descend then has_word t (strlit "cur_p") data /\ has_word t (strlit "cur_n") size
else has_word t (strlit "result") data) /\
globals t=globals s /\ witness_chain (memory t) lo hi root (f::fs) /\
decoder_rank free (f::fs) (resolve_mode descend)<decoder_rank free (f::fs) 2.
Proof.
intros Top R Bound Chain E;unfold resolve_tail in E.
cbv [witness_loop snd Qz3.function_body Ast.guestFn__decode_witness_node_body body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite R in E.
destruct descend;cbn [resolve_mode] in *.
all: destruct (seq_done _ _ _ _ E) as (u & Store & Assigns).
all: assert (Address:=increment_eval s top_key root (n2w 80) Top);unfold increment,top_key in Address.
- assert (V:eval s (RField 3 (Var Local (strlit "r")))=Some(ValWord hash)) by (cbn [eval];rewrite R;reflexivity).
destruct (stored_word _ _ _ _ _ _ Address V Store) as (_ & _ & Same).
destruct (store_keeps_bindings _ _ _ _ Store) as [L G].
destruct (seq_done _ _ _ _ Assigns) as (v & SetP & Rest).
destruct (seq_done _ _ _ _ Rest) as (z & SetN & SetMode).
destruct (assignment_state _ _ _ _ SetP) as (p & P & ->).
cbn [eval] in P;rewrite L,R in P;injection P as <-.
destruct (assignment_state _ _ _ _ SetN) as (n & N0 & ->).
cbn [eval set_var set_locals locals] in N0;rewrite FLOOKUP_UPDATE,L,R in N0;injection N0 as <-.
destruct (assignment_state _ _ _ _ SetMode) as (m & [= <-] & ->).
unfold has_word,top_key,empty_mode in *;cbn [set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE,L;repeat first [assumption|reflexivity|match goal with |- _ /\ _ => split end];try assumption;try reflexivity;
try (eapply witness_metadata_store;[| | |exact Bound|exact Chain|exact Same];lia);
unfold decoder_rank;lia.
- destruct (stored_word s _ _ (Const(n2w 0)) _ (n2w 0) Address eq_refl Store) as (_ & _ & Same).
destruct (store_keeps_bindings _ _ _ _ Store) as [L G].
destruct (seq_done _ _ _ _ Assigns) as (v & SetResult & SetMode).
destruct (assignment_state _ _ _ _ SetResult) as (p & P & ->).
cbn [eval] in P;rewrite L,R in P;injection P as <-.
destruct (assignment_state _ _ _ _ SetMode) as (m & [= <-] & ->).
unfold has_word,top_key,empty_mode in *;cbn [set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE,L;repeat first [assumption|reflexivity|match goal with |- _ /\ _ => split end];try assumption;try reflexivity;
try (eapply witness_metadata_store;[| | |exact Bound|exact Chain|exact Same];lia);
unfold decoder_rank;lia.
Qed.
End Qz88.

Module Qz89.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5c Qz5e Qz61 Qz1 Qz46 Qz4c Qz4d Qz1b Qz60.
Open Scope N_scope.

Import asm.


Definition advance_branch := match snd witness_loop with
| If _ _ (If _ _ (If _ _ (Dec _ _ _ (Seq _ (If _ _
(Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ next)))))))))=> next
| _=>panLang.Skip end.

Lemma updated_branch_cursor mem mem' root lo hi slot fs :
hi<=dimword 64 -> slot<15 -> witness_chain mem lo hi root (BranchFrame slot::fs) ->
mem' (root+n2w 32)%w=panSem.Word(n2w(slot+1)) ->
(forall x,x<>(root+n2w 32)%w -> mem' x=mem x) ->
witness_chain mem' lo hi root (BranchFrame(slot+1)::fs).
Proof.
intros Cap I (NZ & L & U & (_ & Kind & _) & prev & Link & Rest) Written Other.
assert (At:forall i,i<88 -> w2n (root+n2w i)%w=w2n root+i)
by (intros i LT;apply frame_slot_offset;lia).
cbn [witness_chain frame_fields];split;[exact NZ|split;[exact L|split;[exact U|split]]].
- split;[lia|split;[|exact Written]]. rewrite Other;[exact Kind|].
intro E;apply (f_equal w2n) in E;rewrite !At in E by lia;lia.
- exists prev;split.
+ rewrite Other;[exact Link|intro E;apply (f_equal w2n) in E;rewrite At in E by lia;lia].
+ apply (witness_chain_protected fs mem mem' (w2n root+88));auto;try lia.
intros a A;apply Other;intros ->;rewrite At in A by lia;lia.
Qed.

Theorem advance_witness_state {F} (s t:state 64 F) root lo hi slot fs free :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(advance_branch,s)=(None,t) ->
has_word t top_key root /\ has_word t (strlit "slot") (n2w(slot+1)) /\
has_word t empty_mode (n2w 2) /\ globals t=globals s /\
witness_chain (memory t) lo hi root (BranchFrame(slot+1)::fs) /\
decoder_rank free (BranchFrame(slot+1)::fs) 2 < decoder_rank free (BranchFrame slot::fs) 0.
Proof.
intros Small Top Index Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
unfold has_word,empty_mode,top_key in *;cbn [set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE,L;
repeat first [assumption|reflexivity|match goal with |- _ /\ _ => split end].
apply decoder_branch_advance,Small.
Qed.
End Qz89.

Module Qz8a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5c Qz5e Qz61 Qz1 Qz46 Qz4c Qz4d Qz1b Qz60.
Open Scope N_scope.

Import asm.


Import Qz88 Qz89 Qz58 Qz7f.

Import Qz70 Qz5f Qz4a Qz49 Qz4e Qz3c Qz17 Qz6c.

Lemma save_frame_window {F} (s t:state 64 F) q after finish top :
has_word s (strlit "rec") q -> has_word s (strlit "after") after ->
has_word s (strlit "end") finish -> has_word s top_key top ->
w2n q+24<=dimword 64 -> evaluate(save_frame,s)=(None,t) ->
forall a,w2n a<w2n q \/ w2n q+24<=w2n a -> memory t a=memory s a.
Proof.
intros Q A Fin Top Room B.
destruct (seq_done _ _ _ _ B) as (s1 & W0 & B1).
destruct (seq_done _ _ _ _ B1) as (s2 & W8 & B2).
destruct (seq_done _ _ _ _ B2) as (s3 & W16 & B3).
destruct (seq_done _ _ _ _ B3) as (s4 & SetT & B4).
destruct (seq_done _ _ _ _ B4) as (s5 & SetP & SetE).
destruct (store_keeps_bindings _ _ _ _ W0) as [L1 _].
destruct (store_keeps_bindings _ _ _ _ W8) as [L2 _].
assert (Q1:has_word s1 (strlit "rec") q) by (unfold has_word;rewrite L1;exact Q).
assert (Q2:has_word s2 (strlit "rec") q) by (unfold has_word;rewrite L2,L1;exact Q).
assert (F1:has_word s1 (strlit "end") finish) by (unfold has_word;rewrite L1;exact Fin).
assert (T2:has_word s2 top_key top) by (unfold has_word;rewrite L2,L1;exact Top).
destruct (stored_word s s1 (local_word "rec") (local_word "after") _ _ Q A W0) as (_ & _ & M0).
destruct (stored_word s1 s2 _ (local_word "end") _ _ (increment_eval _ _ _ (n2w 8) Q1) F1 W8) as (_ & _ & M8).
destruct (stored_word s2 s3 _ (local_word "top") _ _ (increment_eval _ _ _ (n2w 16) Q2) T2 W16) as (_ & _ & M16).
destruct (assignment_state _ _ _ _ SetT) as (? & _ & ->).
destruct (assignment_state _ _ _ _ SetP) as (? & _ & ->).
destruct (assignment_state _ _ _ _ SetE) as (? & _ & ->).
intros a Outside;cbn [set_var set_locals memory].
rewrite M16,M8,M0;try reflexivity;intros ->;rewrite ?frame_slot_offset in Outside by lia;lia.
Qed.

Theorem validator_push_keeps_witness {F} (s t:state 64 F) hp fp ceiling after finish top :
mapped s -> validator_arena hp fp ceiling s ->
has_word s (strlit "after") after -> has_word s (strlit "end") finish -> has_word s top_key top ->
evaluate(allocate_and_save,s)=(None,t) ->
validator_arena hp fp ceiling t /\ unchanged_below s t (w2n fp) /\
forall a,ceiling<=w2n a -> memory t a=memory s a.
Proof.
intros M Arena A Fini Top E.
destruct (push_scratch_footprint _ _ _ _ _ M Arena E) as [Post Below];split;[exact Post|split;[exact Below|]].
destruct Arena as (sp & [Hp [Fp Sp]] & Order & Ceiling).
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
change (Some [ValWord (n2w 24)]=Some vs) in Args;injection Args as <-.
rewrite (proj1 M) in Look;unfold lookup_code in Look;rewrite scratch_lookup in Look.
destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
match type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
assert (Narg:has_word entry (strlit "n") (n2w 24)).
{ change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
destruct (scratch_sized_return _ entry z ret (proj1 M) Narg B) as (old & low & Old & Lower & Above & Room & -> & Mem & Globals).
change (globals entry) with (globals s) in *;rewrite Sp in Old;injection Old as <-;rewrite Fp in Lower;injection Lower as <-.
specialize (Room ltac:(unfold ordered_arenas in Order;tauto));change (w2n(n2w 24:word 64)) with 24 in Room.
set (q:=scratch_base (n2w 24) sp) in *.
match type of U with evaluate(_,?st)=_=>set (start:=st) in U end.
assert (Pre:has_word start (strlit "rec") q /\ has_word start (strlit "after") after /\
has_word start (strlit "end") finish /\ has_word start top_key top).
{ unfold start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pre as (Q & A' & F' & T').
pose proof (w2n_lt sp).
intros a X;change (memory u a=memory s a).
rewrite (save_frame_window start u q after finish top Q A' F' T' ltac:(lia) U a ltac:(right;lia)).
change (memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz8a.

Module Qz8b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5c Qz5e Qz61 Qz1 Qz46 Qz4c Qz4d Qz1b Qz60.
Open Scope N_scope.

Import asm.


Import Qz88 Qz89 Qz7f.

Import Qz5f Qz4a Qz49 Qz4e Qz3c Qz17 Qz6c.

Import Qz5 Qz3 Qz8a Qz71 Qz53 Qz4f Qz54 Qz3b Qz58 Qz52 Qz51 Qz39 Qz36 Qz70 Qz31.
Import panProps.

Definition unchanged_above {F} (s t:state 64 F) ceiling :=
forall a,ceiling<=w2n a -> memory t a=memory s a.
Local Opaque evaluate guest_table.

Lemma consume_keeps_above {F} (s t:state 64 F) hp fp ceiling top finish :
mapped s -> validator_arena hp fp ceiling s ->
has_word s top_key top -> has_word s (strlit "end") finish ->
evaluate(consume_item,s)=(None,t) -> unchanged_above s t ceiling.
Proof.
intros M Arena Top End E;rewrite consume_shape in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & sh & h & z & u & Args & Look & B & U & ->).
rewrite (proj1 M) in Look.
pose proof (rlp_header_preserves_memory_and_globals _ _ _ _ Look (set_locals ls (dec_clock s)) z _ (proj1 M) B) as Keep.
unfold memory_globals in Keep;injection Keep as Mem G.
set (s1:=set_var (strlit "h") h (set_locals (locals s) z)) in *.
destruct (normal_decl _ _ _ _ _ _ U) as (payload & v & Vp & V & ->).
set (s2:=set_var (strlit "payload") payload s1) in *.
destruct (normal_decl _ _ _ _ _ _ V) as (aval & y & Va & Y & ->).
destruct (addition_inputs _ _ _ _ Va) as (a & bword & _ & _ & ->).
set (s3:=set_var (strlit "after") (ValWord(a+bword)%w) s2) in *.
assert (M3:mapped s3) by (eapply (mapped_preserved _ _ _ _ B);exact M).
assert (A3:validator_arena hp fp ceiling s3).
{ destruct Arena as (sp & Ptr & Order & Cap);exists sp;split;[|auto].
change (arena_pointers z hp fp sp);unfold arena_pointers;rewrite G;exact Ptr. }
assert (Loc:has_word s3 top_key top /\ has_word s3 (strlit "end") finish /\
has_word s3 (strlit "after") (a+bword)%w).
{ unfold has_word,s3,s2,s1,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as (T3 & F3 & After).
rewrite (evaluate_eqn enter_or_advance) in Y;cbn [enter_or_advance evaluate_body] in Y.
destruct (eval s3 _) as [[[w]| | ]|];try discriminate Y.
intros x High;change (memory y x=memory s x).
destruct (negb _).
- destruct (validator_push_keeps_witness s3 y hp fp ceiling _ _ _ M3 A3 After F3 T3 Y) as (_ & _ & H).
rewrite H by assumption;exact (f_equal (fun m=>m x) Mem).
- destruct (assignment_state _ _ _ _ Y) as (? & _ & ->);exact (f_equal (fun m=>m x) Mem).
Qed.

Lemma validator_iteration_keeps_above {F} (s t:state 64 F) hp fp ceiling base limit pos finish top floor ends :
mapped s -> validator_arena hp fp ceiling s -> running_parser s base limit pos finish top floor ends ->
evaluate(snd validator_loop,s)=(None,t) -> unchanged_above s t ceiling.
Proof.
intros M A (P & End & Top & _) E;rewrite validator_body_shape,evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s _) as [[[w]| | ]|];try discriminate E.
destruct (negb _).
- assert (R:@preserves_data F complete_item) by (apply (read_only_sound _ no_reads_sound);reflexivity).
pose proof (R _ _ _ (proj1 M) E) as Eq;unfold memory_globals in Eq;injection Eq as Mem G.
intros x _;now rewrite Mem.
- exact (consume_keeps_above s t hp fp ceiling top finish M A Top End E).
Qed.

Theorem validator_loop_keeps_above {F} (s t:state 64 F) hp fp ceiling base limit n :
mapped s -> validator_arena hp fp ceiling s -> parser_invariant base limit s n ->
evaluate(While (fst validator_loop) (snd validator_loop),s)=(None,t) -> unchanged_above s t ceiling.
Proof.
revert s t;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s t M Arena Inv Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (eval s (fst validator_loop)) as [[[w]| | ]|] eqn:G;try discriminate Run.
destruct (negb _) eqn:Go;[|injection Run as <-;intros x _;reflexivity].
destruct Inv as [[Stop _]|(pos & finish & top & floor & ends & Live & ->)].
{ rewrite validator_guard in G;cbn [eval local_word] in G;rewrite Stop in G;
change (Some(ValWord(n2w 0:word 64))=Some(ValWord w)) in G;injection G as <-;discriminate Go. }
destruct (clock s=?0);[discriminate Run|].
destruct (evaluate(snd validator_loop,dec_clock s)) as [[r|] u] eqn:E.
- destruct r;try discriminate Run.
+ exfalso;exact (break_free_sound (snd validator_loop) eq_refl (dec_clock s) u E).
+ exfalso;exact (falls_without_continue_sound (snd validator_loop) eq_refl (dec_clock s) u E).
- destruct (live_body_descends (dec_clock s) u base limit pos finish top floor ends M Live E) as (m & smaller & next).
assert (Eff:@within_region F (snd validator_loop)).
{ cbv [validator_loop snd Qz3.function_body Ast.guestFn__rlp_validate_items_body body];validator_effect. }
assert (Start:region s (dec_clock s) hp fp ceiling) by (split;[exact M|split;[exact Arena|repeat split;reflexivity]]).
destruct (Eff _ _ _ _ _ _ _ Start E Logic.I) as (Mu & Au & Below).
pose proof (validator_iteration_keeps_above (dec_clock s) u hp fp ceiling base limit pos finish top floor ends M Arena Live E) as Prior.
intros x X;rewrite (IH _ smaller u t Mu Au next Run x X);exact (Prior x X).
Qed.
Lemma falls_without_return {F} p : falls_without_continue p=true ->
forall (s t:state 64 F) v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
induction p;intros ok st t vret E;try discriminate ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|discriminate E];destruct (bool_decide _);[|discriminate E].
destruct (evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact (IHp ok _ _ vret B).
- destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];discriminate E.
- destruct (eval st e) as [[[w]|fs|nm fs]|], (eval st e0);try discriminate E;destruct (mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as [A B];destruct (evaluate(p1,st)) as [[r|] u] eqn:U.
+ injection E as -> ->;exact (IHp1 A _ _ vret U).
+ exact (IHp2 B _ _ vret E).
- apply Bool.andb_true_iff in ok as [A B];destruct (eval st e) as [[[w]|fs|nm fs]|];try discriminate E.
destruct (negb _);[exact (IHp1 A _ _ vret E)|exact (IHp2 B _ _ vret E)].
- destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct (evaluate(b,_)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E];destruct (evaluate(p,_)) as [r z] eqn:U;injection E as -> _;exact (IHp ok _ _ vret U).
Qed.

Lemma while_without_return {F} g p : falls_without_continue p=true ->
forall (s t:state 64 F) v,evaluate(While g p,s)<>(Some(panSem.Return v),t).
Proof.
intros Shape s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct (evaluate(p,dec_clock s)) as [r u] eqn:B.
assert (Small:clock u<clock s) by (pose proof (evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K;lia).
destruct r as [r|];[destruct r|];try discriminate E;try exact (IH _ Small u eq_refl t v E).
injection E as -> ->;exact (falls_without_return p Shape _ _ _ B).
Qed.

Theorem validator_return_keeps_above {F} (s t:state 64 F) hp fp ceiling value :
mapped s -> validator_arena hp fp ceiling s ->
evaluate(Qz3.function_body Ast.guestFn__rlp_validate_items_body,s)=(Some(panSem.Return value),t) ->
unchanged_above s t ceiling.
Proof.
intros M Arena E;rewrite validator_entry_shape in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & B1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ B1) as (pos & v & P & B2 & ->).
destruct (returned_decl _ _ _ _ _ _ _ B2) as (finish & y & End & B3 & ->).
destruct (addition_inputs _ _ _ _ End) as (base & len & Base & Len & ->).
cbn [local_word eval set_var set_locals locals] in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change (FLOOKUP (locals s) (strlit "p")=Some pos) in P.
change (FLOOKUP (locals s) (strlit "p")=Some(ValWord base)) in Base;rewrite Base in P;injection P as <-.
destruct (returned_decl _ _ _ _ _ _ _ B3) as (one & z & [= <-] & Z & ->).
match type of Z with evaluate(_,?st)=_=>set (entry:=st) in * end.
set (limit:=cursor_offset base (base+len)%w).
assert (off:cursor_offset base base=0) by (unfold cursor_offset;rewrite WORD_SUB_REFL;reflexivity).
assert (ranked:parser_invariant base limit entry (live_rank base limit base [])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list (word 64));split;[|reflexivity].
unfold running_parser,has_word;cbn [entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Z;cbn [evaluate_body] in Z;rewrite fix_clock_evaluate in Z.
destruct (evaluate(While (fst validator_loop) (snd validator_loop),entry)) as [[r|] final] eqn:Loop.
- injection Z as -> ->;exfalso;exact (while_without_return _ (snd validator_loop) eq_refl _ _ _ Loop).
- rewrite evaluate_eqn in Z;cbn [evaluate_body eval] in Z;destruct (_<=?_) ;[injection Z as _ <-|discriminate Z].
exact (validator_loop_keeps_above entry final hp fp ceiling base limit _ M Arena ranked Loop).
Qed.
End Qz8b.

Module Qz8c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition normal_or_return (r:option(result 64)) :=
match r with None|Some(panSem.Return _)=>True | _=>False end.

Lemma ordinary_call_exit {F} f args (s t:state 64 F) r :
evaluate(Call (Some(None,None)) f args,s)=(r,t) -> normal_or_return r ->
exists vs p ls rt v u, extra.OPT_MMAP (eval s) args=Some vs /\
lookup_code (code s) f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),u) /\
r=None /\ t=set_locals (locals s) u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;
[destruct (lookup_code _ _ _) as [[p [ls rt]]|] eqn:L|];try (intros [= <- <-];contradiction).
destruct (clock s=?0);[intros [= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct (evaluate(p,_)) as [[z|] u] eqn:E;[destruct z|];try (intros [= <- <-];contradiction).
destruct (negb _);[intros [= <- <-];contradiction|intros [= <- <-] _;eauto 12].
Qed.

Definition releasing_handler eid key fn args : prog 64 :=
Seq (Call (Some(None,None)) fn args) (Raise eid (Var Local key)).
Lemma releasing_handler_exit {F} eid key fn args (s t:state 64 F) r :
evaluate(releasing_handler eid key fn args,s)=(r,t) -> normal_or_return r -> False.
Proof.
unfold releasing_handler;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate(Call _ _ _,s)) as [[z|] u] eqn:E.
- intros [= <- <-] Good;destruct (ordinary_call_exit _ _ _ _ _ E Good) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate.
- rewrite evaluate_eqn;cbn [evaluate_body];destruct (FLOOKUP _ _),(eval u (Var Local key));try (intros [= <- <-];contradiction).
destruct (_ && _)%bool;intros [= <- <-];contradiction.
Qed.

Lemma caught_call_exit {F} f args eid key fn cleanup (s t:state 64 F) r :
evaluate(Call (Some(None,Some(eid,(key,releasing_handler eid key fn cleanup)))) f args,s)=(r,t) ->
normal_or_return r ->
exists vs p ls rt v u, extra.OPT_MMAP (eval s) args=Some vs /\
lookup_code (code s) f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return v),u) /\
r=None /\ t=set_locals (locals s) u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;
[destruct (lookup_code _ _ _) as [[p [ls rt]]|] eqn:L|];try (intros [= <- <-];contradiction).
destruct (clock s=?0);[intros [= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct (evaluate(p,_)) as [[z|] u] eqn:E;[destruct z|];try (intros [= <- <-];contradiction).
- destruct (negb _);[intros [= <- <-];contradiction|intros [= <- <-] _;eauto 12].
- destruct (bool_decide _);[destruct (FLOOKUP _ _) |];try (intros [= <- <-];contradiction).
destruct (_ && _)%bool;[intros H G;exfalso;eapply releasing_handler_exit;eassumption|intros [= <- <-];contradiction].
Qed.

Lemma seq_return_after {F} (p q:prog 64) (s t:state 64 F) v :
(forall (a b:state 64 F) w,evaluate(p,a)<>(Some(panSem.Return w),b)) ->
evaluate(Seq p q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(p,s)=(None,u) /\ evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros No E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:P;[injection E as -> ->;exfalso;exact (No _ _ _ P)|eauto].
Qed.
Lemma mark_lookup : FLOOKUP guest_table (strlit "scratch_mark")=
Some ([],(function_body guestFn_scratch_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma release_lookup : FLOOKUP guest_table (strlit "scratch_release")=
Some ([(strlit "m",One)],(function_body guestFn_scratch_release,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma validate_lookup : FLOOKUP guest_table (strlit "_rlp_validate_items_body")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma mark_result {F} pc ls rt (s t:state 64 F) sp v :
lookup_code guest_table (strlit "scratch_mark") []=Some(pc,(ls,rt)) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord sp /\ t=empty_locals (set_locals ls (dec_clock s)).
Proof.
unfold lookup_code;rewrite mark_lookup;destruct (_ && _)%bool;[intros [= <- <- <-] P E|discriminate].
rewrite evaluate_eqn in E;cbn [function_body guestFn_scratch_mark body evaluate_body eval set_locals dec_clock set_clock globals] in E;rewrite P in E.
destruct (_<=?_) eqn:Ok;[injection E as <- <-;auto|discriminate E].
Qed.
Lemma release_result {F} pc ls rt (s t:state 64 F) sp v :
lookup_code guest_table (strlit "scratch_release") [ValWord sp]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s |+ (strlit "scratch_ptr",ValWord sp) /\ memory t=memory s.
Proof.
unfold lookup_code;rewrite release_lookup;destruct (_ && _)%bool;[intros [= <- <- <-] E|discriminate].
unfold function_body in E;cbn [guestFn_scratch_release body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E.
match type of E with context [eval ?entry ?ex]=>assert (V:eval entry ex=Some(ValWord sp)) by (change (FLOOKUP (FEMPTY |+ (strlit "m",ValWord sp)) (strlit "m")=Some(ValWord sp));rewrite FLOOKUP_UPDATE;reflexivity);rewrite V in E end.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_);[injection E as <- <-;auto|discriminate E].
Qed.

Lemma return_zero_state {F} (s t:state 64 F) v :
evaluate(panLang.Return (Const(n2w 0)),s)=(Some(panSem.Return v),t) -> t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body eval];destruct (_<=?_);[intros [= _ <-];reflexivity|discriminate]. Qed.

Definition scratch_frame_restored {F} (s t:state 64 F) hp fp sp :=
arena_pointers t hp fp sp /\ unchanged_below s t (w2n fp) /\ unchanged_above s t (w2n sp).

Theorem validate_items_restores_frame {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->
scratch_frame_restored s t hp fp sp.
Proof.
intros M Ptr Ord E;destruct (evaluate_invariants _ _ _ _ E) as (Dom & _ & Endian & _).
unfold function_body in E;cbn [guestFn_rlp_validate_items body] in E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (zero & y & [= <-] & Body & ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set (start:=entry) in *;set (h:=handler) in * end.
assert (No:forall (a b:state 64 F) v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct (caught_call_exit _ _ _ _ _ _ a b _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ No Body) as (middle & Hand & Tail).
destruct (caught_call_exit _ _ _ _ _ _ start middle _ Hand I) as (vs & body0 & ls0 & sh & result0 & parsed & A & L0 & Run & _ & ->).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,validate_lookup in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>set (input:=entry) in * end.
assert (Arena:validator_arena hp fp (w2n sp) input) by (exists sp;split;[exact Ptr|split;[exact Ord|lia]]).
assert (R:region s input hp fp (w2n sp)) by (split;[exact M|split;[exact Arena|repeat split;reflexivity]]).
destruct (validator_body_region s input parsed hp fp _ _ R Run I) as (Mp & (temp & Pp & _ & _) & Lower).
pose proof (validator_return_keeps_above input parsed hp fp _ _ M Arena Run) as Upper.
assert (NoR:forall (a b:state 64 F) v,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word start (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn [extra.OPT_MMAP eval set_locals locals] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_locals code] in Look;rewrite (proj1 Mp) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
pose proof (return_zero_state _ _ _ Finish) as Final. subst y.
unfold scratch_frame_restored;split.
- change (arena_pointers done0 hp fp sp);destruct Pp as (H & P & _);unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- split;[split;[exact Dom|split;[exact Endian|]]|];intros a Bound;change (memory done0 a=memory s a);rewrite Mem;[apply (proj2 (proj2 Lower))|apply Upper];exact Bound.
Qed.
End Qz8c.

Module Qz8d.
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

Definition sha_body := function_body guestFn_sha256.
Definition sha_step := Seq (discard "sha256_block" [Var Global (strlit "sha_st");hash_ptr])
(Assign Local (strlit "i") (increment (strlit "i") (n2w 64))).
Definition sha_rank {F} (s:state 64 F) :=
match eval s hash_ptr with Some(Val(Word w))=>heapEnd-w2n w | _=>0 end.
Local Opaque guest_table evaluate.
Lemma sha_progress {F} (s t:state 64 F) : mapped s -> evaluate(sha_step,s)=(None,t) ->
sha_rank t<sha_rank s.
Proof.
intros M E;pose proof E as Run;unfold sha_step in E;destruct (seq_done _ _ _ _ E) as (u & C & S).
destruct (discard_done _ _ _ _ C) as [_ [vs args]];cbn [extra.OPT_MMAP] in args.
destruct (eval s (Var Global (strlit "sha_st"))),(eval s hash_ptr) as [actual|] eqn:ptr;try discriminate args.
cbn [hash_ptr local_arg eval extra.OPT_MMAP] in ptr.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I;try discriminate ptr.
pose proof (indexed_pointer s "p" base idx B I) as A.
pose proof (sha_call_reads s u _ hash_ptr _ M A C) as Valid.
pose proof (counter_effect_sound (strlit "p") sha_step 0 eq_refl s base B) as K.
pose proof (counter_effect_sound (strlit "i") sha_step 64 eq_refl s idx I) as Inc.
rewrite Run,(proj1 WORD_ADD_0) in K;rewrite Run in Inc.
unfold sha_rank,hash_ptr;rewrite A,(indexed_pointer _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn [ValWord];unfold writable_base in Valid;unfold word_add at 1;rewrite w2n_n2w;
change (w2n (n2w 64:word 64)) with 64;rewrite N.mod_small;
change heapEnd with 33806089704 in *;change (dimword 64) with 18446744073709551616;lia.
Qed.

Definition sha_prices := fold_left add_nested (map strlit
["sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish"]) header_costs.
Lemma sha_prices_sound {F}: @term_sound F sha_prices.
Proof. exact (fold_property add_nested (@term_sound F) (@add_nested_sound F) _ _ (@header_costs_sound F)). Qed.
Lemma sha_step_price {F} : @terminating_budget F sha_step 1.
Proof. apply (nested_quote_sound sha_prices sha_prices_sound);vm_compute;reflexivity. Qed.

Definition sha_window := 2*(1+heapEnd).
Lemma sha_loop_price {F} g : @terminating_budget F (While g sha_step) sha_window.
Proof.
intros s r t M E Ok.
set (inv:=fun (st:state 64 F) n=>mapped st /\ n=1+sha_rank st).
assert (Bound:clock s<=2*(1+sha_rank s)+clock t).
{ eapply (ranked_while g sha_step inv 2);[|split;auto|exact E|exact Ok].
intros st n v ret u [T ->] guard nz pos Run Good;split.
- pose proof (sha_step_price (dec_clock st) _ _ T Run Good) as Price;cbn [dec_clock clock set_clock] in Price;lia.
- destruct ret as [exit|];[destruct exit|];try lia.
+ exfalso;exact (no_continue sha_step eq_refl _ _ Run).
+ exists (1+sha_rank u);split;[|split;[exact (mapped_preserved _ _ _ _ Run T)|reflexivity]].
pose proof (sha_progress (dec_clock st) u T Run) as Smaller;change (sha_rank (dec_clock st)) with (sha_rank st) in Smaller;lia. }
assert (Cap:sha_rank s<=heapEnd) by
(unfold sha_rank;destruct (eval s hash_ptr) as [[[w]| | ]|];lia).
unfold sha_window;lia.
Qed.

Definition sha_ticks := 18446744181174958418.
Theorem sha_budget {F} : @terminating_callee F (strlit "sha256") sha_ticks.
Proof.
apply (term_checked_callee _ [(strlit "p",One);(strlit "len",One);(strlit "out",One)] sha_body One);
[vm_compute;reflexivity|].
assert (weaken:forall p n m,@terminating_budget F p n -> n<=m -> @terminating_budget F p m)
by (intros p n m P L s r t M E G;pose proof (P s r t M E G);lia).
eapply weaken;[|shelve].
unfold sha_body,function_body;cbn [guestFn_sha256 body].
Ltac sha_quote := match goal with |- @terminating_budget _ ?p _ =>
let q:=eval vm_compute in (nested_quote sha_prices p) in
lazymatch q with Some ?k=>exact (nested_quote_sound sha_prices sha_prices_sound p k ltac:(vm_compute;reflexivity)) end end.
apply term_seq;[sha_quote|];apply term_decl,term_seq;[apply sha_loop_price|sha_quote].
Unshelve. apply N.le_refl.
Qed.
End Qz8d.

Module Qz8e.
Import Base Classical.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzf Qz1 Qz2 Qz31 Qzb Qz6 Qz33.
Open Scope N_scope.

Section Bound.
Context {F:Type}.
Variable I:state 64 F->Prop.
Hypothesis dec_inv : forall st,I st -> I (dec_clock st).
Hypothesis exec_inv : forall p st r u,I st -> evaluate(p,st)=(r,u) -> I u.
Variable charge:prog 64->N.
Lemma fine_unit_loop project key guard body limit b
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(price:forall st k,I st -> source_work charge body st=Some k -> k<=b) :
forall s k,I s -> source_work charge (While guard body) s=Some k ->
k<=charge (While guard body)+(charge (While guard body)+b)*limit.
Proof.
set (remaining:=fun st:state 64 F=>limit-ordered_index project st key).
assert (ranked:forall n s k,remaining s=n -> I s -> source_work charge (While guard body) s=Some k ->
k<=charge (While guard body)+(charge (While guard body)+b)*n).
{ induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros st k <- valid W. rewrite source_work_unfold in W;cbn [work_layer] in W.
unfold enters_loop in W. destruct (eval st guard) as [[[v]|fs|nm fs]|] eqn:G;try solve [injection W as <-;lia].
destruct (bool_decide (v=n2w 0)) eqn:Z;cbn [negb andb] in W;[injection W as <-;lia|].
destruct (clock st=?0);cbn [negb] in W;[injection W as <-;lia|].
destruct (taken _ _ G ltac:(intro A;apply (proj2 (bool_decide_spec _)) in A;congruence)) as (w & Word & Lt).
pose proof (nested_stride_sound _ _ _ stride (dec_clock st) w Word) as delta.
destruct (evaluate(body,dec_clock st)) as [r u] eqn:E;rewrite ?E in delta.
rewrite <-source_work_unfold in W.
destruct (source_work_total charge body (dec_clock st)) as [j J];rewrite J in W.
pose proof (price _ _ (dec_inv st valid) J) as small.
assert (rank:remaining st=limit-project w) by (unfold remaining;now rewrite (ordered_index_word project _ _ _ Word)).
destruct r as [r|];[destruct r|];cbn [repeats_loop] in W;
try solve [contradiction|injection W as <-;nia].
assert (rank':remaining u=limit-(project w+1)) by (unfold remaining;rewrite (ordered_index_word project _ _ _ delta);now rewrite next).
destruct (source_work_total charge (While guard body) u) as [m M];rewrite M in W.
pose proof (IH (remaining u) ltac:(lia) u m eq_refl (exec_inv _ _ _ _ (dec_inv _ valid) E) M).
injection W as <-;nia. }
intros s k valid W. pose proof (ranked _ _ _ eq_refl valid W).
assert (remaining s<=limit) by (unfold remaining;lia);nia.
Qed.

Definition iteration_price (g:exp 64) body b :=
let price key limit:=if limit <? dimword 64 then match nested_stride key body with
| Some 1=>Some ((charge (While g body)+b)*limit) | _=>None end else None in
match g with Cmp Lower (Var Local key) rhs=>price key (literal_limit rhs)
| Cmp Less (Var Local key) rhs=>price key (signed_limit rhs) | _=>None end.
Lemma iteration_price_sound g body b extra :
iteration_price g body b=Some extra ->
(forall st k,I st -> source_work charge body st=Some k -> k<=b) ->
forall st k,I st -> source_work charge (While g body) st=Some k -> k<=charge (While g body)+extra.
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn [iteration_price] in Q;match type of Q with context [?l <? ?u] => destruct (N.ltb_spec l u) as [safe|] end;[|discriminate Q];
destruct (nested_stride _ _) as [[|[x|x|]]|] eqn:S;try discriminate Q;injection Q as <-.
- eapply (fine_unit_loop w2n);[| |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change (1 mod dimword 64) with 1;rewrite N.mod_small;lia.
+ intros st v G nz. destruct (lower_true _ _ _ _ G nz) as (w & upper & W & U & L).
exists w;split;[exact W|pose proof (literal_limit_sound _ _ _ U);lia].
- eapply (fine_unit_loop signed_index);[| |exact S|exact B].
+ intros;apply (signed_index_step _ 1 (signed_limit g2));lia.
+ intros; eapply signed_guard_taken;eassumption.
Qed.
End Bound.
End Qz8e.

Module Qz8f.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzc Qzf.
Open Scope N_scope.

Import option.
Import extra.
Import Qz10 Qz11 Qz5 Qz0.
Import mlstring.
Import string.
Import Ast.
Import Qz3 Qzb.

Import Qz7c Qz8e.
Section Quote.
Variable charge : prog 64 -> N.
Fixpoint quote_layer (callee:mlstring -> option N) (p:prog 64) : option N :=
prefix_grade (charge p) (match p with
| Dec _ _ _ b=>quote_layer callee b
| Seq x y=>sum_grades (quote_layer callee x) (quote_layer callee y)
| If _ x y=>both_cost N.max (quote_layer callee x) (quote_layer callee y)
| While g b=>match loop_extra_price charge g b with Some n=>Some n | None=>
match quote_layer callee b with Some n=>iteration_price charge g b n | None=>None end end
| Call (Some(_,Some(_,(_,h)))) f _ | DecCall _ _ f _ h =>
sum_grades (callee f) (quote_layer callee h)
| Call _ f _=>callee f
| _=>Some 0 end).
Fixpoint guest_quote_from (seed:mlstring->option N) (depth:nat) (p:prog 64) :=
quote_layer (fun name=>match seed name with
| Some k=>Some k
| None=>match depth with
| O=>None
| Datatypes.S d=>match FLOOKUP guest_table name with
| Some(_, (b,_))=>guest_quote_from seed d b | None=>None end end end) p.
Definition guest_quote := guest_quote_from (fun _=>None).

Context {F:Type}.
Section Domain.
Variable accept : (word 64->Prop)->Prop.
Definition admissible (s:state 64 F) := code s=guest_table /\ accept (memaddrs s).
Lemma admissible_after p s r t : evaluate(p,s)=(r,t) -> admissible s -> admissible t.
Proof. intros E [C D];split;[exact (eq_trans (evaluate_code_invariant _ _ _ _ E) C)|rewrite (proj1 (evaluate_invariants _ _ _ _ E));exact D]. Qed.
Definition bounded_body p price := forall (s:state 64 F) k, admissible s ->
source_work charge p s=Some k -> k<=price.
Definition bounded_call (callee:mlstring->option N) :=
forall f args p sh price, FLOOKUP guest_table f=Some(args,(p,sh)) ->
callee f=Some price -> bounded_body p price.
Local Opaque guest_table source_work evaluate loop_extra_price iteration_price.
Lemma call_quote_bound callee (sound:bounded_call callee) (s:state 64 F) name args cont price extra :
admissible s -> callee name=Some price ->
(forall sh r t k, admissible t -> cont sh r t=Some k -> k<=extra) ->
forall n,call_work (source_work charge) s name args cont=Some n -> n<=price+extra.
Proof.
intros C Q post n W;unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia].
unfold lookup_code in W;rewrite (proj1 C) in W.
destruct (FLOOKUP guest_table name) as [[ps [b ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia]. destruct (clock s=?0);[injection W as <-;lia|].
match type of W with context [evaluate (b,?entry)] => set (st:=entry) in * end.
destruct (evaluate(b,st)) as [r t] eqn:E.
destruct (source_work charge b st) as [j|] eqn:J, (cont ret r t) as [h|] eqn:H;try discriminate W.
pose proof (sound _ _ _ _ _ L Q st _ C J).
pose proof (post _ _ _ _ (admissible_after _ _ _ _ E C) H).
injection W as <-;lia.
Qed.

Lemma quote_layer_sound callee : bounded_call callee -> forall p price,
quote_layer callee p=Some price -> bounded_body p price.
Proof.
intros sound p;revert p;fix IH 1;intros p price Q st k C W.
pose proof W as original. rewrite source_work_unfold in W;destruct p;cbn [quote_layer] in Q;cbn [work_layer] in W;
try discriminate Q;try solve [rewrite Q in W;congruence || (injection W as <-;lia)].
- destruct (quote_layer callee p) as [n|] eqn:G;[|discriminate Q].
injection Q as <-. destruct (eval st e) as [v|];[destruct (bool_decide _)|];try solve [injection W as <-;lia].
rewrite <-source_work_unfold in W. destruct (source_work charge p _) as [j|] eqn:J;[|discriminate W].
pose proof (IH _ _ G (set_locals (locals st |+ (m,v)) st) _ C J);injection W as <-;lia.
- destruct (quote_layer callee p1) as [a|] eqn:A,(quote_layer callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate(p1,st)) as [[r|] t] eqn:E;rewrite <-?source_work_unfold in W;
destruct (source_work charge p1 st) as [i|] eqn:I;try discriminate W;pose proof (IH _ _ A _ _ C I).
+ injection W as <-;lia.
+ destruct (source_work charge p2 t) as [j|] eqn:J;[|discriminate W].
pose proof (IH _ _ B _ _ (admissible_after _ _ _ _ E C) J);injection W as <-;lia.
- destruct (quote_layer callee p1) as [a|] eqn:A,(quote_layer callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval st e) as [[[w]|fs|nm fs]|];try solve [injection W as <-;lia].
destruct (negb _);rewrite <-source_work_unfold in W;
match type of W with context [source_work _ ?q ?t] =>
destruct (source_work charge q t) eqn:J;[|discriminate W];
match goal with G:quote_layer callee q=Some _ |- _ =>pose proof (IH _ _ G _ _ C J) end end;
injection W as <-;lia.
- destruct (loop_extra_price charge e p) as [extra|] eqn:Qloop in Q.
+ injection Q as <-. exact (checked_loop_price _ _ _ _ st k Qloop (proj1 C) original).
+ destruct (quote_layer callee p) as [b|] eqn:child in Q;[|discriminate Q].
destruct (iteration_price charge e p b) as [extra|] eqn:P in Q;[|discriminate Q]. injection Q as <-.
eapply (iteration_price_sound admissible (fun t H=>H : admissible (dec_clock t)) (fun q t r u A E=>admissible_after _ _ _ _ E A) _ _ _ _ _ P);[exact (IH _ _ child)|exact C|exact original].
- destruct (callee m) as [a|] eqn:A;destruct o as [[dest [[tag [v h]]|]]|];try discriminate Q.
all: try (destruct (quote_layer callee h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all: match type of W with context [call_work _ _ _ _ ?cont] =>
destruct (call_work (source_work charge) st m l cont) as [j|] eqn:J;[|discriminate W];
injection W as <- end.
all: try solve [assert (Z:j<=a+0) by (eapply (call_quote_bound _ sound _ _ _ _ _ _ C A);[|exact J];intros ret r t z Code H;destruct r as [[]|];injection H as <-;lia);lia].
assert (j<=a+b).
{ eapply (call_quote_bound _ sound _ _ _ _ _ _ C A);[|exact J].
intros ret r t z Code H;destruct r as [[]|];try (injection H as <-;lia).
destruct (bool_decide _);[destruct (FLOOKUP _ _);[destruct (andb _ _)|]|];try (injection H as <-;lia).
match type of H with source_work _ _ ?entry=_ => exact (IH _ _ B entry _ Code H) end. }
lia.
- destruct (callee m0) as [a|] eqn:A,(quote_layer callee p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. match type of W with context [call_work _ _ _ _ ?cont] =>
destruct (call_work (source_work charge) st m0 l cont) as [j|] eqn:J;[|discriminate W] end.
assert (j<=a+b).
{ eapply (call_quote_bound _ sound _ _ _ _ _ _ C A);[|exact J].
intros ret r t z Code H;destruct r as [[]|];try (injection H as <-;lia).
destruct (andb _ _);[|injection H as <-;lia]. match type of H with source_work _ _ ?entry=_ => exact (IH _ _ B entry _ Code H) end. }
injection W as <-;lia.
Qed.
Theorem guest_quote_from_sound seed :
bounded_call seed -> forall depth p price, guest_quote_from seed depth p=Some price -> bounded_body p price.
Proof.
intros S depth;induction depth as [|d IH];intros p n;cbn [guest_quote_from];apply quote_layer_sound.
- intros f args q ret price found Q. cbn beta in Q. destruct (seed f) eqn:P in Q;[injection Q as <-;exact (S _ _ _ _ _ found P)|discriminate Q].
- intros f args q ret price found Q. cbn beta in Q. destruct (seed f) eqn:P in Q;[injection Q as <-;exact (S _ _ _ _ _ found P)|]. rewrite found in Q;exact (IH _ _ Q).
Qed.
End Domain.
Theorem guest_quote_sound depth p price :
guest_quote depth p=Some price -> forall (s:state 64 F) k,code s=guest_table ->
source_work charge p s=Some k -> k<=price.
Proof.
intros Q s k C W; exact (guest_quote_from_sound (fun _=>True) (fun _=>None) ltac:(intros f args q ret n found bad;discriminate bad) depth p price Q s k (conj C Logic.I) W).
Qed.
End Quote.
Example jumpdest_quote :
guest_quote statement_steps 1 (function_body guestFn_op_jumpdest)=Some 54.
Proof. vm_compute;reflexivity. Qed.
End Qz8f.

Module Qz90.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzc Qzf.
Open Scope N_scope.

Import option.
Import extra.
Import Qz8f Qzb Qz5 Qz10 Qz11 Qz3 Qz1.
Import string.
Import mlstring.

Import Ast.

Definition dispatch_guard (op:word 64) (e:exp 64) : option bool :=
match e with Cmp c (Var Local x) (panLang.Const w) =>
if bool_decide (x=strlit "op") then Some(asm.word_cmp c op w) else None
| _=>None end.

Lemma dispatch_guard_sound {F} op e b (s:state 64 F) :
has_word s (strlit "op") op -> dispatch_guard op e=Some b ->
eval s e=Some(ValWord (if b then n2w 1 else n2w 0)).
Proof.
intros local G;destruct e;try discriminate G.
destruct e1;try discriminate G. destruct v;try discriminate G.
destruct e2;try discriminate G. cbn [dispatch_guard] in G.
destruct (bool_decide _) eqn:E;[|discriminate G]. apply bool_decide_spec in E;subst.
injection G as <-. cbn [eval];rewrite local;reflexivity.
Qed.

(** None in the second component denotes a path consisting entirely of
    tests and skips. A selected leaf ends control flow on every outcome. *)
Definition route := (N * option (prog 64))%type.
Definition add_prefix n (r:route) : route := (n+fst r,snd r).
Definition call_return (a b:prog 64) :=
match a,b with panLang.Call _ _ _,panLang.Return _=>true | _,_=>false end.

Fixpoint dispatch_route (op:word 64) (p:prog 64) : option route :=
match p with
| panLang.Skip=>Some(statement_steps p,None)
| panLang.Return _|Raise _ _=>Some(0,Some p)
| If e l r=>match dispatch_guard op e with
| Some b=>option_map (add_prefix (statement_steps p)) (if b then dispatch_route op l else dispatch_route op r)
| None=>None end
| Seq a b=>if call_return a b then Some(0,Some p) else
match dispatch_route op a with
| Some(n,None)=>option_map (add_prefix (statement_steps p+n)) (dispatch_route op b)
| Some(n,Some q)=>Some(statement_steps p+n,Some q)
| None=>None end
| _=>None end.

Definition route_spec {F} (p:prog 64) (s:state 64 F) (r:route) :=
match r with
| (n,None)=>evaluate(p,s)=(None,s) /\ source_work statement_steps p s=Some n
| (n,Some leaf)=>fst(evaluate(leaf,s))<>None /\ evaluate(p,s)=evaluate(leaf,s) /\
source_work statement_steps p s=prefix_grade n (source_work statement_steps leaf s)
end.

Lemma return_exits {F} e (s:state 64 F) : fst(evaluate(panLang.Return e,s))<>None.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);[destruct (_<=?_)|];discriminate. Qed.
Lemma raise_exits {F} id e (s:state 64 F) : fst(evaluate(Raise id e,s))<>None.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (FLOOKUP _ _),(eval s e);try discriminate;
destruct (andb _ _);discriminate. Qed.
Lemma call_return_exits {F} a b (s:state 64 F) : call_return a b=true -> fst(evaluate(Seq a b,s))<>None.
Proof.
destruct a,b;try discriminate;intros _;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate _) as [[r|] u];[discriminate|apply return_exits].
Qed.

Lemma route_here {F} p (s:state 64 F) : fst(evaluate(p,s))<>None -> route_spec p s (0,Some p).
Proof.
intros exit;split;[exact exit|split;[reflexivity|]].
destruct (source_work_total statement_steps p s) as [k ->];reflexivity.
Qed.

Lemma work_seq {F} a b (s:state 64 F) :
source_work statement_steps (Seq a b) s=
prefix_grade (statement_steps (Seq a b)) (match evaluate(a,s) with
| (None,t)=>sum_grades (source_work statement_steps a s) (source_work statement_steps b t)
| _=>source_work statement_steps a s end).
Proof. rewrite source_work_unfold;cbn [work_layer];destruct (evaluate _) as [[r|] t];now rewrite <-!source_work_unfold. Qed.

Lemma route_prefixed {F} p q (s:state 64 F) r n :
route_spec q s r -> evaluate(p,s)=evaluate(q,s) ->
source_work statement_steps p s=prefix_grade n (source_work statement_steps q s) ->
route_spec p s (add_prefix n r).
Proof.
destruct r as [k [leaf|]];cbn [route_spec add_prefix fst snd];intros H E W.
- destruct H as [exit [run price]];split;[exact exit|split;[congruence|]].
destruct (source_work_total statement_steps leaf s) as [j J];rewrite W,price,J.
unfold prefix_grade;cbn [option_map];f_equal;lia.
- destruct H as [run price];split;[congruence|rewrite W,price;reflexivity].
Qed.

Theorem dispatch_route_sound {F} op p r :
dispatch_route op p=Some r -> forall s:state 64 F,has_word s (strlit "op") op -> route_spec p s r.
Proof.
revert r;induction p;intros route R st local;cbn [dispatch_route] in R;try discriminate R.
- injection R as <-;split;[rewrite evaluate_eqn;reflexivity|].
rewrite source_work_unfold;reflexivity.
- destruct (call_return p1 p2) eqn:leaf;[injection R as <-;apply route_here,call_return_exits,leaf|].
destruct (dispatch_route op p1) as [[n [q|]]|] eqn:A;try discriminate R.
+ injection R as <-. change (route_spec (Seq p1 p2) st (add_prefix (statement_steps (Seq p1 p2)) (n,Some q))).
specialize (IHp1 _ eq_refl st local). pose proof IHp1 as [exit [same W]].
apply (route_prefixed _ p1);[exact IHp1| |].
* rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,same.
destruct (evaluate (q,st)) as [[res|] u];[reflexivity|contradiction].
* rewrite work_seq,same. destruct (evaluate (q,st)) as [[res|] u];[reflexivity|contradiction].
+ destruct (dispatch_route op p2) as [rest|] eqn:B;[|discriminate R].
injection R as <-. destruct (IHp1 _ eq_refl st local) as [pass work].
apply (route_prefixed _ p2);[exact (IHp2 _ eq_refl st local)| |].
* rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];now rewrite fix_clock_evaluate,pass.
* rewrite work_seq,pass,work. destruct (source_work_total statement_steps p2 st) as [j ->].
change (Some(statement_steps (Seq p1 p2)+(n+j))=Some((statement_steps (Seq p1 p2)+n)+j));now rewrite N.add_assoc.
- destruct (dispatch_guard op e) as [b|] eqn:G;[|discriminate R].
pose proof (dispatch_guard_sound _ _ _ _ local G) as guard.
destruct b;match type of R with context [dispatch_route op ?p] =>
destruct (dispatch_route op p) as [rest|] eqn:A;[|discriminate R];
injection R as <-;apply (route_prefixed _ p);
[first [exact (IHp1 _ eq_refl st local)|exact (IHp2 _ eq_refl st local)]|
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite guard;reflexivity|
rewrite (source_work_unfold _ (If _ _ _));cbn [work_layer];rewrite guard;rewrite (source_work_unfold _ p);reflexivity] end.
- injection R as <-;apply route_here,raise_exits.
- injection R as <-;apply route_here,return_exits.
Qed.

Definition dispatcher := function_body guestFn_op_dispatch.
Definition dispatch_price op depth :=
match dispatch_route (n2w op) dispatcher with
| Some(n,Some p)=>prefix_grade n (guest_quote statement_steps depth p)
| _=>None end.

Local Opaque dispatcher guest_table.
Theorem dispatch_price_sound {F} op depth price (s:state 64 F) k :
dispatch_price op depth=Some price -> code s=guest_table -> has_word s (strlit "op") (n2w op) ->
source_work statement_steps dispatcher s=Some k -> k<=price.
Proof.
intros P C local W. unfold dispatch_price in P. destruct (dispatch_route (n2w op) dispatcher) as [[n [p|]]|] eqn:R in P;try discriminate P.
destruct (guest_quote statement_steps depth p) as [q|] eqn:Q in P;[|discriminate P].
injection P as <-. destruct (dispatch_route_sound _ _ _ R s local) as [_ [_ H]].
destruct (source_work_total statement_steps p s) as [j J].
pose proof (guest_quote_sound _ _ _ _ Q s _ C J). rewrite J in H;rewrite H in W;injection W as <-;lia.
Qed.

Example jumpdest_dispatch_price : dispatch_price 91 2=Some 217.
Proof. vm_compute;reflexivity. Qed.
Example stop_dispatch_price : dispatch_price 0 2=Some 43.
Proof. vm_compute;reflexivity. Qed.

Definition dispatcher_leaf (p:prog 64) :=
match p with Seq (panLang.Call _ _ _) (panLang.Return _) | Raise _ _=>true | _=>false end.
Definition route_ceiling limit opcode :=
match dispatch_route (n2w (N.of_nat opcode)) dispatcher with
| Some(n,Some p)=>dispatcher_leaf p && (n<=?limit)
| _=>false end.
Definition opcode_bytes := List.seq 0 256.
Example checked_dispatch_routes : List.forallb (route_ceiling 183) opcode_bytes=true.
Proof. vm_compute;reflexivity. Qed.
End Qz90.

Module Qz91.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzc Qzf.
Open Scope N_scope.

Import option.
Import extra.
Import Qz10 Qzb Qz0.
Import Qz7c.
Import Qz3.
Import Ast.
Example memory_loop_prices :
loop_prices statement_steps (function_body guestFn_memcpy)=Some(38,96) /\
loop_prices statement_steps (function_body guestFn_memzero)=Some(36,65).
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1 Qz12.
Import string.
Import mlstring.
Import finite_map.
Import Qz5 Qz8f.
Import SourceSemantics.
Definition memory_fine_price name :=
if bool_decide (name=strlit "memcpy") then Some(38+96*39853227350) else
if bool_decide (name=strlit "memzero") then Some(36+65*39853227350) else None.
Lemma memory_fine_sound {F} :
@bounded_call statement_steps F (fun D=>D=ordinaryDomain) memory_fine_price.
Proof.
intros name args p ret price L Q.
unfold memory_fine_price in Q;destruct (bool_decide _) eqn:C in Q.
- apply bool_decide_spec in C;subst name;rewrite (proj2 scan_code_lookup) in L;injection L as _ <- _.
injection Q as <-. intros s k [_ D] W.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj1 memory_loop_prices) W).
pose proof (guest_memory_budget _ (proj1 checked_memory_routines) s D);lia.
- destruct (bool_decide _) eqn:Z in Q;[|discriminate Q]. apply bool_decide_spec in Z;subst name.
rewrite (proj1 scan_code_lookup) in L;injection L as _ <- _.
injection Q as <-. intros s k [_ D] W.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj2 memory_loop_prices) W).
pose proof (guest_memory_budget _ (proj2 checked_memory_routines) s D);lia.
Qed.

Lemma memcpy_fine_by_length {F} (s:state 64 F) size k :
size+32<dimword 64 -> has_word s (strlit "n") (n2w size) ->
source_work statement_steps (function_body guestFn_memcpy) s=Some k ->
k<=38+96*(size/8+size mod 8).
Proof.
intros cap arg W. pose proof (guest_scan_cost _ s _ (proj1 actual_scans) cap arg) as C.
rewrite scan_cost_exact in C.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj1 memory_loop_prices) W);lia.
Qed.
End Qz91.

Module Qz92.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz90 Qz91 Qz8f Qzc Qz10 Qzb Qz5 Qz17 Qz1.
Open Scope N_scope.
Definition cached_price (m:summary_map) f :=
match FLOOKUP m f with Some n=>Some n|None=>memory_fine_price f end.
Definition remember_price (m:summary_map) f :=
match cached_price m f with Some _=>m|None=>
match FLOOKUP guest_table f with Some(_, (p,_))=>
match quote_layer statement_steps (cached_price m) p with Some n=>m |+ (f,n)|None=>m end
| None=>m end end.
Definition price_pass (m:summary_map) (ds:list(decl 64)) := List.fold_left (fun acc d=>match d with
| Function f=>remember_price acc (name f)|_=>acc end) ds m.
Fixpoint guest_prices (passes:nat) : summary_map :=
match passes with O=>FEMPTY|S n=>price_pass (guest_prices n) guestAst end.

Section Sound.
Context {F:Type}.
Definition cache_sound m := @bounded_call statement_steps F (fun D=>D=ordinaryDomain) (cached_price m).
Local Opaque guest_table.
Lemma remember_price_sound m name : cache_sound m -> cache_sound (remember_price m name).
Proof.
intros S. unfold remember_price. destruct (cached_price m name);[exact S|].
destruct (FLOOKUP guest_table name) as [[args [p ret]]|] eqn:L;[|exact S].
destruct (quote_layer statement_steps (cached_price m) p) as [n|] eqn:Q;[|exact S].
intros f params q sh price found entry. unfold cached_price in entry;rewrite FLOOKUP_UPDATE in entry.
destruct (decide _) as [same|diff].
- subst f;rewrite L in found;injection found as _ <- _;injection entry as <-.
exact (quote_layer_sound _ _ _ S _ _ Q).
- exact (S _ _ _ _ _ found entry).
Qed.
Lemma price_pass_sound m ds : cache_sound m -> cache_sound (price_pass m ds).
Proof. revert m;induction ds as [|d ds IH];intros m S;[exact S|].
apply IH;destruct d;try exact S;apply remember_price_sound,S. Qed.
Lemma guest_prices_sound n : cache_sound (guest_prices n).
Proof. induction n;[apply (@memory_fine_sound F)|apply price_pass_sound,IHn]. Qed.





End Sound.


Definition known_prices (qs:list(option N)) := List.fold_right (fun x n=>match x with Some _=>S n | None=>n end) O qs.
End Qz92.

Module Qz93.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4a.
Open Scope N_scope.
Import Qz51 Qz52 Qz3.
Import Ast.
Definition global_call {F} f := forall (vs:list (panSem.v 64)) pc ls sh,lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
forall (s t:state 64 F) r, code s=guest_table -> evaluate(pc,s)=(r,t) -> globals t=globals s.
Definition global_env {F} allow := forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame (p:prog 64) := match p with
| Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _ =>true | _=>false end.
Fixpoint globals_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>globals_check allow a && globals_check allow b
| Dec _ _ _ b=>globals_check allow b
| DecCall _ _ f _ b=>allow f && globals_check allow b
| panLang.Call (Some(None,None)) f _=>allow f
| _=>elementary_global_frame p end.
Definition global_frame {F} p := forall (s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) -> globals t=globals s.
Local Opaque guest_table evaluate.
Lemma elementary_globals {F} p : elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn [elementary_global_frame] in Check;try discriminate Check;
try match type of Check with (match ?k with Local=>_ | Global=>_ end)=_=>destruct k;[|discriminate Check] end;
intros st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat first [solve [injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma globals_check_sound {F} allow : @global_env F allow -> forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn [globals_check];try apply elementary_globals.
all:intros Check st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;reflexivity];destruct (bool_decide _);[|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?x)=_=>exact (IHp Check x _ _ C B) end.
- apply Bool.andb_true_iff in Check as [L R];destruct (evaluate(p1,st)) as [[res|] u] eqn:B;
[injection E as <- <-;exact (IHp1 L _ _ _ C B)|].
rewrite (IHp2 R _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact (IHp1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as [L R];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IHp1 L _ _ _ C E)|exact (IHp2 R _ _ _ C E)].
- destruct o as [[[dst|][handler|]]|];try (cbn [elementary_global_frame] in Check;discriminate Check).
destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];
pose proof (Env _ Check _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try destruct (negb _);injection E as <- <-;exact G.
- apply Bool.andb_true_iff in Check as [Cf Cp];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];pose proof (Env _ Cf _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try solve [injection E as <- <-;exact G].
destruct (_ && _)%bool;[|injection E as <- <-;exact G];destruct (evaluate(p,_)) as [o z] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?x)=_=>exact (eq_trans (IHp Cp x _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) T) G) end.
Qed.
End Qz93.

Module Qz94.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4a.
Open Scope N_scope.
Definition scratch_credit (gs:fmap mlstring (panSem.v 64)) :=
match FLOOKUP gs (strlit "scratch_ptr"),FLOOKUP gs (strlit "frame_mem_ptr") with
| Some(Val(Word p)),Some(Val(Word low))=>
if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8
| _,_=>2+dimword 64/8 end.

Lemma scratch_credit_range gs : 0<scratch_credit gs<dimword 64.
Proof.
assert (Closed:0<2+dimword 64/8<dimword 64) by (vm_compute;split;discriminate || reflexivity).
unfold scratch_credit;destruct (FLOOKUP gs (strlit "scratch_ptr")) as [[[p]| | ]|],(FLOOKUP gs (strlit "frame_mem_ptr")) as [[[low]| | ]|];try exact Closed.
destruct (N.leb_spec (w2n low) (w2n p));[|exact Closed].
pose proof (w2n_lt p);assert ((w2n p-w2n low)/8<=dimword 64/8) by (apply N.Div0.div_le_mono;lia).
change (dimword 64/8) with 2305843009213693952 in *;change (dimword 64) with 18446744073709551616 in *;lia.
Qed.

Lemma scratch_call_spends {F} bytes pc ls sh (s t:state 64 F) value :
code s=guest_table -> 8<=w2n bytes ->
lookup_code guest_table (strlit "scratch_alloc") [ValWord bytes]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
scratch_credit (globals t)<scratch_credit (globals s).
Proof.
intros C Size L E;unfold lookup_code in L;rewrite scratch_lookup_sized in L;
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply (scratch_sized_return bytes _ _ _) in E;[|exact C|unfold has_word;
change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord bytes)) (strlit "n")=Some(ValWord bytes));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as (p & low & P & Low & Above & Room & _ & _ & G).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in P;
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
unfold scratch_credit;cbn [globals set_locals] in G;rewrite G,!FLOOKUP_UPDATE;
rewrite P,Low;change ((if w2n low<=?w2n(scratch_base bytes p) then 1+(w2n(scratch_base bytes p)-w2n low)/8 else 2+dimword 64/8) <
(if w2n low<=?w2n p then 1+(w2n p-w2n low)/8 else 2+dimword 64/8));destruct (N.leb_spec (w2n low) (w2n (scratch_base bytes p)));[|lia].
destruct (N.leb_spec (w2n low) (w2n p)) as [Ord|Bad].
- specialize (Room Ord).
assert (Div:((w2n (scratch_base bytes p)-w2n low)+1*8)/8<=(w2n p-w2n low)/8) by (apply N.Div0.div_le_mono;lia).
rewrite (N.div_add (w2n (scratch_base bytes p)-w2n low) 1 8) in Div by lia;lia.
- pose proof (w2n_lt (scratch_base bytes p));assert ((w2n (scratch_base bytes p)-w2n low)/8<=dimword 64/8) by (apply N.Div0.div_le_mono;lia);lia.
Qed.
End Qz94.

Module Qz95.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4a.
Open Scope N_scope.
Import Qz51 Qz52 Qz3.
Import Ast.
Import Qz93.
Import Qz94 Qz3c Qz3e Qz1b Qz3.
Definition inactive {F} key (s:state 64 F) := has_word s key (n2w 0).
Definition halt_or_spend {F} key (s t:state 64 F) := inactive key t \/ scratch_credit (globals t)<scratch_credit (globals s).
Definition progress_check {F} key p := forall (s t:state 64 F), code s=guest_table -> inactive key s ->
evaluate(p,s)=(None,t) -> halt_or_spend key s t.

Definition plain_step allow key p := globals_check allow p && Qz3e.framed key p.
Definition scratch_args (args:list (exp 64)) := match args with [Const w]=>8<=?w2n w|_=>false end.
Fixpoint progress_after_reset allow key (p:prog 64) := match p with
| Seq a b=>plain_step allow key a && progress_after_reset allow key b
| If _ a b=>progress_after_reset allow key a && progress_after_reset allow key b
| Dec name _ _ b=>bool_decide(name<>key) && progress_after_reset allow key b
| DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc") then
scratch_args args && globals_check allow b
else bool_decide(name<>key) && allow f && progress_after_reset allow key b
| _=>Qz3e.framed key p end.

Lemma local_binding_inactive {F} key name v (s u:state 64 F) : name<>key -> inactive key s ->
inactive key (set_var name v (set_locals (locals s) u)).
Proof. intros D I;unfold inactive,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct (decide _);congruence || exact I. Qed.
Lemma leave_inactive {F} key name (s z:state 64 F) : name<>key -> inactive key z -> inactive key (leave_local s z name).
Proof. intros D I;unfold inactive,has_word,leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;
destruct (decide _);congruence || exact I. Qed.
Lemma plain_step_normal {F} allow key p : @global_env F allow -> plain_step allow key p=true ->
forall (s t:state 64 F), code s=guest_table -> inactive key s -> evaluate(p,s)=(None,t) ->
inactive key t /\ globals t=globals s.
Proof.
intros Env C s t Code Old E;apply Bool.andb_true_iff in C as [G Fr];split;
[unfold inactive,has_word;rewrite (framed_sound key p Fr s t None E Logic.I);exact Old|
exact (globals_check_sound _ Env _ G s t _ Code E)].
Qed.
Lemma scratch_args_sound {F} args (s:state 64 F) vs : scratch_args args=true ->
extra.OPT_MMAP (eval s) args=Some vs -> exists bytes,vs=[ValWord bytes] /\ 8<=w2n bytes.
Proof.
destruct args as [|e [|e2 es]];try discriminate;destruct e;try discriminate;
cbn [scratch_args extra.OPT_MMAP eval];intros Size [= <-];exists w;split;[reflexivity|apply N.leb_le,Size].
Qed.
Local Opaque guest_table evaluate.
Theorem progress_after_reset_sound {F} allow key : @global_env F allow ->
forall p,progress_after_reset allow key p=true -> @progress_check F key p.
Proof.
intros Env p;induction p;cbn [progress_after_reset];
try solve [intros C s t Code I E;left;unfold inactive,has_word;rewrite (framed_sound key _ C s t None E Logic.I);exact I].
- intros C st t Code I E;apply Bool.andb_true_iff in C as [D C];apply bool_decide_spec in D.
destruct (normal_decl _ _ _ _ _ _ E) as (v & u & _ & B & ->).
destruct (IHp C (set_var m v st) u Code (local_binding_inactive _ _ _ st st D I) B) as [H|H];
[left;apply leave_inactive;assumption|right;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as [Ca Cb];destruct (seq_done _ _ _ _ E) as (u & A & B).
destruct (plain_step_normal _ _ _ Env Ca _ _ Code I A) as [Old G];destruct (IHp2 Cb u t (eq_trans (evaluate_code_invariant _ _ _ _ A) Code) Old B) as [H|H];
[left;exact H|right;rewrite <-G;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as [Ca Cb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (eval st e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[apply (IHp1 Ca st t Code I E)|apply (IHp2 Cb st t Code I E)].
- intros C st t Code I E;destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & u & z & Args & L & Run & B & ->);rewrite Code in L.
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Run) Code) as Cu.
destruct (bool_decide _) eqn:Alloc.
+ apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as [Size G];
destruct (scratch_args_sound _ _ _ Size Args) as (w & -> & W).
right;change (scratch_credit (globals z)<scratch_credit (globals st)).
rewrite (globals_check_sound _ Env _ G (set_var m v (set_locals (locals st) u)) _ _ Cu B).
exact (scratch_call_spends _ _ _ _ (dec_clock st) _ _ Code W L Run).
+ repeat rewrite Bool.andb_true_iff in C;destruct C as [[D Safe] Tail];apply bool_decide_spec in D.
pose proof (Env _ Safe _ _ _ _ L (set_locals ls (dec_clock st)) _ _ Code Run) as G.
match type of B with evaluate(_,?entry)=_=>destruct (IHp Tail entry z Cu (local_binding_inactive _ _ _ st u D I) B) as [H|H] end.
* left;apply leave_inactive;assumption.
* right;change (scratch_credit (globals z)<scratch_credit (globals st));change (scratch_credit (globals z)<scratch_credit (globals u)) in H;rewrite G in H;exact H.
Qed.
End Qz95.

Module Qz96.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4a.
Open Scope N_scope.
Import Qz51 Qz52 Qz3.
Import Ast.
Import Qz93.
Definition read_grant allow f := match FLOOKUP guest_table f with
| Some (_,(p,_))=>if read_only allow p then grant f allow else allow | None=>allow end.
Lemma read_grant_sound {F} allow f : @read_env F allow -> @read_env F (read_grant allow f).
Proof.
intro Env;unfold read_grant;destruct (FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|exact Env].
destruct (read_only allow p) eqn:Check;[|exact Env];apply grant_sound;[exact Env|eapply read_only_entry;eassumption].
Qed.
Definition erase_read_env := fold_left read_grant (map strlit ["min";"mpt_fail";"memeq";"common_prefix_length"]) no_reads.
Import Qz72.
Lemma erase_reads_sound {F} : @read_env F erase_read_env.
Proof. exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F)). Qed.
Definition erase_global_env := grant (strlit "node_invalidate") erase_read_env.
Lemma invalidate_entry : FLOOKUP guest_table (strlit "node_invalidate") =
Some ([(strlit "nd",One)],(function_body guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma erase_globals_sound {F} : @global_env F erase_global_env.
Proof.
intros f A;unfold erase_global_env,grant in A;destruct (decide _) as [Eq|D].
- subst f. intros vs pc ls sh L. unfold lookup_code in L. rewrite invalidate_entry in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
assert (Empty:@global_env F (fun _=>false)) by (intros n Bad;discriminate Bad).
exact (globals_check_sound (fun _=>false) Empty (function_body guestFn_node_invalidate) eq_refl).
- intros vs pc ls sh L s t r C E;exact (f_equal snd
(erase_reads_sound f A _ _ _ _ L s t r C E)).
Qed.
End Qz96.

Module Qz97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Definition framed {F} (orig s:state 64 F) hp fp sp :=
mapped s /\ ordered_arenas hp fp sp /\ scratch_frame_restored orig s hp fp sp.
Definition frame_program {F} (p:prog 64) := forall (orig s t:state 64 F) hp fp sp r,
framed orig s hp fp sp -> evaluate(p,s)=(r,t) -> successful r -> framed orig t hp fp sp.
Definition frame_call {F} f := forall (args:list (panSem.v 64)) b ls rt,lookup_code guest_table f args=Some(b,(ls,rt)) ->
forall (orig s t:state 64 F) hp fp sp v, framed orig s hp fp sp ->
evaluate(b,s)=(Some(panSem.Return v),t) -> framed orig t hp fp sp.

Lemma frame_read {F} p : @preserves_data F p -> @frame_program F p.
Proof.
intros Read orig s t hp fp sp r (M & Ord & Ptr & Low & Hi) E ok.
pose proof (Read s t r (proj1 M) E) as D;unfold memory_globals in D;injection D as Mem G.
destruct (evaluate_invariants _ _ _ _ E) as (Dom & _ & Be & _).
split;[exact (mapped_preserved _ _ _ _ E M)|split;[exact Ord|]].
split;[unfold arena_pointers;rewrite G;exact Ptr|split].
- apply (region_chain _ s _ _ Low);repeat split;try assumption;intros;rewrite Mem;reflexivity.
- intros a A;rewrite Mem;exact (Hi a A).
Qed.
Lemma frame_read_call {F} f : @preserves_call F f -> @frame_call F f.
Proof. intros C args b ls rt L orig s t hp fp sp v Pre E;exact (frame_read _ (C _ _ _ _ L) _ _ _ _ _ _ _ Pre E I). Qed.

Lemma validator_framed_call {F} : @frame_call F (strlit "rlp_validate_items").
Proof.
assert (Lookup:FLOOKUP guest_table (strlit "rlp_validate_items")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_validate_items,One))) by (vm_compute;reflexivity).
intros args b ls rt L orig s t hp fp sp v (M & Ord & Ptr & Low & High) E.
unfold lookup_code in L;rewrite Lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
destruct (validate_items_restores_frame s t hp fp sp v M Ptr Ord E) as (Post & Low' & High').
split;[exact (mapped_preserved _ _ _ _ E M)|split;[exact Ord|]].
split;[exact Post|split;[exact (region_chain _ _ _ _ Low Low')|]].
intros a A;rewrite High',High by exact A;reflexivity.
Qed.
Lemma frame_seq {F} p q : @frame_program F p -> @frame_program F q -> @frame_program F (Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [o u] eqn:A;destruct o;[injection E as <- <-;exact (P _ _ _ _ _ _ _ Pre A ok)|exact (Q _ _ _ _ _ _ _ (P _ _ _ _ _ _ _ Pre A Logic.I) E ok)].
Qed.
Lemma frame_if {F} g p q : @frame_program F p -> @frame_program F q -> @frame_program F (If g p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|];try solve [injection E as <- <-;contradiction];destruct (negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma frame_dec {F} key shape e p : @frame_program F p -> @frame_program F (Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Pre A ok) end.
Qed.
Lemma frame_bind_read {F} key shape fn args p :
@frame_call F fn -> @frame_program F p -> @frame_program F (DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite (proj1 (proj1 Pre)) in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:B;[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
pose proof (Read _ _ _ _ L orig (set_locals ls (dec_clock s)) z hp fp cap _ Pre B) as Post.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Post A ok) end.
Qed.
Lemma frame_while {F} g p : @frame_program F p -> @frame_program F (While g p).
Proof.
intros P orig s;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[|injection E as <- <-;exact Pre].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [o u] eqn:A;pose proof (evaluate_clock _ _ _ _ A) as spent;cbn [clock dec_clock set_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I)|apply (IH (clock u) ltac:(lia) u eq_refl t hp fp cap r (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I) E ok)].
Qed.
Lemma frame_standalone {F} fn args : @frame_call F fn ->
@frame_program F (Call (Some(None,None)) fn args).
Proof.
intros C orig s t hp fp sp r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite (proj1 (proj1 Pre)) in E;destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] u] eqn:B;[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[injection E as <- <-;contradiction|injection E as <- <-].
exact (C _ _ _ _ L orig (set_locals ls (dec_clock s)) u hp fp sp _ Pre B).
Qed.
Lemma frame_entry {F} f args b rt :
FLOOKUP guest_table f=Some(args,(b,rt)) -> @frame_program F b -> @frame_call F f.
Proof.
intros L P vs pc ls sh;unfold lookup_code;rewrite L;destruct (_ && _)%bool;[intros [= <- <- <-]|discriminate].
intros; eapply P;[eassumption|eassumption|exact I].
Qed.

Ltac rlp_frame_effect callee :=
first [apply frame_read;apply (read_only_sound _ rlp_length_read_only);reflexivity
|apply frame_standalone;exact callee
|apply frame_dec;rlp_frame_effect callee
|apply frame_seq;rlp_frame_effect callee
|apply frame_if;rlp_frame_effect callee
|apply frame_bind_read;[first [exact callee|apply frame_read_call;exact rlp_header_preserves_memory_and_globals|apply frame_read_call;apply rlp_length_read_only;reflexivity]|rlp_frame_effect callee]
|apply frame_while;rlp_frame_effect callee].
Lemma item_total_framed {F} : @frame_call F (strlit "rlp_item_total").
Proof.
apply (frame_entry _ [(strlit "p",One);(strlit "len",One)] (function_body guestFn_rlp_item_total) One).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_rlp_item_total body];rlp_frame_effect (@validator_framed_call F).
Qed.
Lemma list_count_framed {F} : @frame_call F (strlit "rlp_list_count").
Proof.
apply (frame_entry _ [(strlit "p",One);(strlit "len",One)] (function_body guestFn_rlp_list_count) One).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_rlp_list_count body];rlp_frame_effect (@item_total_framed F).
Qed.
Theorem item_framed {F} : @frame_call F (strlit "rlp_item").
Proof.
apply (frame_entry _ [(strlit "p",One);(strlit "len",One)] (function_body guestFn_rlp_item) (Comb [One;One;One;One])).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_rlp_item body];rlp_frame_effect (@list_count_framed F).
Qed.

Corollary item_keeps_witness {F} (args:list (panSem.v 64)) b ls rt (s t:state 64 F) hp fp sp hi top fs v :
lookup_code guest_table (strlit "rlp_item") args=Some(b,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi top fs ->
evaluate(b,s)=(Some(panSem.Return v),t) ->
scratch_frame_restored s t hp fp sp /\ witness_chain (memory t) (w2n sp) hi top fs.
Proof.
intros L M P O Bound Chain E.
assert (Pre:framed s s hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct (item_framed _ _ _ _ L s s t hp fp sp v Pre E) as (_ & _ & Keep).
split;[exact Keep|eapply witness_chain_protected;[apply N.le_refl|exact Bound| |exact Chain]].
intros a [Low _];exact ((proj2 (proj2 Keep)) a Low).
Qed.
End Qz97.

Module Qz98.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5c Qz5e Qz61 Qz1 Qz46 Qz4c Qz4d Qz1b Qz60.
Open Scope N_scope.

Import Qz3a.
Definition finish_witness_node key : prog 64 :=
Seq (restore_slot top_key 0) (Assign Local (strlit "result") (Var Local key)).

Fixpoint find_finish (p:prog 64) (key:mlstring) : option (prog 64) :=
match p with
| Seq (Assign Local dst (panLang.Load One (Op asm.Add [Var Local base;Const offset])))
(Assign Local result (Var Local src)) =>
if decide(src=key) then Some p else None
| Seq a b | If _ a b => match find_finish a key with Some q=>Some q | None=>find_finish b key end
| Dec _ _ _ tail | DecCall _ _ _ _ tail => find_finish tail key
| _=>None end.



Lemma finish_witness_node_state {F} key (s t:state 64 F) root node lo hi f fs free :
key<>top_key -> has_word s key node -> has_word s top_key root ->
has_word s empty_mode (n2w 0) -> hi<=dimword 64 ->
witness_chain (memory s) lo hi root (f::fs) ->
evaluate(finish_witness_node key,s)=(None,t) ->
exists prev,has_word t top_key prev /\ has_word t (strlit "result") node /\
has_word t empty_mode (n2w 0) /\ globals t=globals s /\ memory t=memory s /\
witness_chain (memory t) lo hi prev fs /\
decoder_rank free fs 0<decoder_rank free (f::fs) 0.
Proof.
intros Diff Node Top Mode Bound (NZ & L & U & Fields & prev & Link & Rest) Run.
destruct (seq_done _ _ _ _ Run) as (u & Read & Save).
assert (Slot:memory s (root+n2w 0)%w=Word prev) by (rewrite (proj1 WORD_ADD_0);exact Link).
pose proof (restore_slot_state s u top_key 0 root prev Top Slot Read) as ->.
assert (Current:has_word (set_var top_key (ValWord prev) s) key node).
{ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
pose proof (assign_from_word _ _ _ _ _ Current Save) as ->.
exists prev;unfold has_word,top_key,empty_mode in *;cbn [set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE;repeat first [assumption|reflexivity|match goal with |- _ /\ _ => split end].
- apply (witness_chain_protected fs (memory s) (memory s) (w2n root+88));auto;lia.
- apply decoder_pop.
Qed.
End Qz98.

Module Qz99.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5c Qz5e Qz61 Qz1 Qz46 Qz4c Qz4d Qz1b Qz60.
Open Scope N_scope.

Import Qz3a.
Import Qz98.

Definition copy_frame_field key dst src : prog 64 :=
Store (increment key (n2w dst)) (panLang.Load One (increment top_key (n2w src))).
Definition finish_node_fields key :=
Seq (copy_frame_field key 8 48)
(Seq (copy_frame_field key 16 56) (finish_witness_node key)).

(** Identify the complete write-and-pop suffix in both guest arms. *)
Fixpoint find_node_fields (p:prog 64) key : option (prog 64) :=
match p with
| Seq (Store (Op asm.Add [Var Local dst;Const _]) _) (Seq (Store _ _) (Seq (Assign _ _ _) (Assign _ _ _))) =>
if decide(dst=key) then Some p else None
| Seq a b | If _ a b=>match find_node_fields a key with Some q=>Some q|None=>find_node_fields b key end
| Dec _ _ _ q | DecCall _ _ _ _ q=>find_node_fields q key
| _=>None end.



Lemma copy_frame_field_effect {F} key dst src (s t:state 64 F) node root :
has_word s key node -> has_word s top_key root -> evaluate(copy_frame_field key dst src,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\
memory t (node+n2w dst)%w=memory s (root+n2w src)%w /\
forall x,x<>(node+n2w dst)%w -> memory t x=memory s x.
Proof.
intros Node Root E;destruct (store_keeps_bindings _ _ _ _ E) as (L & G).
unfold copy_frame_field in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
rewrite (increment_eval _ _ _ _ Node),(increment_eval _ _ _ _ Root) in E.
cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec (pred_set.IN (root+n2w src)%w (memaddrs s)));[|discriminate E].
destruct (is_wf_shape (structs s) One);[|discriminate E].
cbn [flatten mem_stores] in E;unfold mem_store in E.
destruct (classical_dec (pred_set.IN (node+n2w dst)%w (memaddrs s)));[|discriminate E].
injection E as <-;cbn [memory set_memory].
split;[exact L|split;[exact G|split]].
- rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
- intros x D;rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.

Theorem finish_node_fields_state {F} key (s t:state 64 F) root node lo hi f fs free :
key<>top_key -> has_word s key node -> has_word s top_key root -> has_word s empty_mode (n2w 0) ->
w2n node+24<=lo -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(finish_node_fields key,s)=(None,t) ->
exists prev,has_word t top_key prev /\ has_word t (strlit "result") node /\
has_word t empty_mode (n2w 0) /\ globals t=globals s /\
witness_chain (memory t) lo hi prev fs /\
decoder_rank free fs 0<decoder_rank free (f::fs) 0.
Proof.
intros Diff N T M Room Bound Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & First & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Second & Pop).
destruct (copy_frame_field_effect key 8 48 s u node root N T First) as (L1 & G1 & W1 & O1).
assert (U:forall key w,has_word s key w -> has_word u key w) by (intros a w;unfold has_word;rewrite L1;auto).
destruct (copy_frame_field_effect key 16 56 u v node root (U _ _ N) (U _ _ T) Second) as (L2 & G2 & W2 & O2).
assert (V:forall key w,has_word s key w -> has_word v key w) by (intros a w;unfold has_word;rewrite L2,L1;auto).
assert (Valid:lo<=hi) by (destruct Chain as (_ & A & B & _);lia).
assert (CV:witness_chain (memory v) lo hi root (f::fs)).
{ apply (witness_chain_protected _ (memory s) _ lo);try assumption;try lia.
intros x A;rewrite O2,O1;try reflexivity;intros ->;rewrite frame_slot_offset in A by lia;lia. }
destruct (finish_witness_node_state key v t root node lo hi f fs free Diff (V _ _ N)
(V _ _ T) (V _ _ M) Bound CV Pop) as (prev & Top & Result & Mode & G & Mem & C & Decreased).
exists prev;rewrite G2,G1 in G;auto 8.
Qed.
End Qz99.

Module Qz9a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5c Qz5e Qz61 Qz1 Qz46 Qz4c Qz4d Qz1b Qz60.
Open Scope N_scope.

Import asm.


Import Qz88 Qz89 Qz58 Qz7f Qz3c Qz64.

Definition branch_updates := match snd witness_loop with
| If _ _ (If _ _ (If _ _ (Dec _ _ _ (Seq _ (If _ _
(Dec _ _ _ (Dec _ _ _ updates)))))))=>updates
| _=>panLang.Skip end.

Definition child_address : exp 64 := Op Add [Var Local (strlit "br");panLang.Const(n2w 32);
Panop Mul [Var Local (strlit "i");panLang.Const(n2w 8)]].

Lemma child_address_eval {F} (s:state 64 F) br slot :
has_word s (strlit "br") br -> has_word s (strlit "i") (n2w slot) ->
eval s child_address=Some(ValWord(br+n2w(32+slot*8))%w).
Proof.
intros Br I;unfold child_address;cbn [eval extra.OPT_MMAP];rewrite Br,I.
change (Some(ValWord(br+(n2w 32+((n2w slot*n2w 8)+n2w 0)))%w)=Some(ValWord(br+n2w(32+slot*8))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.

Lemma update_occupancy {F} (s t:state 64 F) root lo hi f fs guard :
has_word s top_key root -> hi<=dimword 64 ->
witness_chain (memory s) lo hi root (f::fs) ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
locals t=locals s /\ globals t=globals s /\ witness_chain (memory t) lo hi root (f::fs).
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Run) as [L G];split;[exact L|split;[exact G|]].
apply (witness_metadata_store (memory s) (memory t) lo hi root f fs 40);try assumption;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.

Theorem branch_updates_advance {F} (s t:state 64 F) br root rv lo hi slot fs free :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
has_word s (strlit "br") br -> has_word s (strlit "result") rv ->
w2n br+176<=lo -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(branch_updates,s)=(None,t) ->
has_word t top_key root /\ has_word t (strlit "slot") (n2w(slot+1)) /\
has_word t empty_mode (n2w 2) /\ globals t=globals s /\
witness_chain (memory t) lo hi root (BranchFrame(slot+1)::fs) /\
decoder_rank free (BranchFrame(slot+1)::fs) 2 < decoder_rank free (BranchFrame slot::fs) 0.
Proof.
intros Small Top Idx Br Rv Room Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Child & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Occupancy & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _
(child_address_eval _ _ _ Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (ChainU:witness_chain (memory u) lo hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ lo);try assumption;try lia.
intros a A;apply Other;intros ->;rewrite frame_slot_offset in A by lia;lia. }
assert (TopU:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
destruct (update_occupancy u v root lo hi _ _ _ TopU Cap ChainU Occupancy) as (Lv & Gv & ChainV).
assert (TopV:has_word v top_key root) by (unfold has_word;rewrite Lv,L;exact Top).
assert (IdxV:has_word v (strlit "i") (n2w slot)) by (unfold has_word;rewrite Lv,L;exact Idx).
destruct (advance_witness_state v t root lo hi slot fs free Small TopV IdxV Cap ChainV Cursor)
as (T & S & M & FinalG & C & Rank).
rewrite Gv,G in FinalG;auto 8.
Qed.

Lemma initialized_branch_pointer {F} (s t:state 64 F) q br arr p n v :
has_word s (strlit "rec2") q -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(frame_init (strlit "rec2"),s)=(Some(panSem.Return v),t) ->
memory t (q+n2w 16)%w=Word br.
Proof.
intros Q B A P Narg E.
pose proof (branch_trace _ _ _ _ _ _ Q B A P Narg) as Trace.
destruct (store_trace_sound s s t _ _ _ _ v eq_refl Trace E) as (_ & _ & M).
rewrite M,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor].
Qed.

Lemma frame_load_value {F} (s:state 64 F) root offset w v :
has_word s top_key root -> memory s (root+n2w offset)%w=Word w ->
eval s (panLang.Load One (increment top_key (n2w offset)))=Some v -> v=ValWord w.
Proof.
intros Top M E;cbn [eval] in E;rewrite (increment_eval _ _ _ _ Top) in E;
cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec _) ;[rewrite M in E;now injection E|discriminate E].
Qed.

Definition resume_branch := Dec (strlit "br") One (panLang.Load One (increment top_key (n2w 16)))
(Dec (strlit "i") One (panLang.Load One (increment top_key (n2w 32))) branch_updates).



Theorem resume_witness_branch {F} (s t:state 64 F) br root rv lo hi slot fs free :
slot<15 -> has_word s top_key root -> has_word s (strlit "result") rv ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=lo -> hi<=dimword 64 ->
witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) ->
has_word t top_key root /\ has_word t (strlit "slot") (n2w(slot+1)) /\
has_word t empty_mode (n2w 2) /\ globals t=globals s /\
witness_chain (memory t) lo hi root (BranchFrame(slot+1)::fs) /\
decoder_rank free (BranchFrame(slot+1)::fs) 2 < decoder_rank free (BranchFrame slot::fs) 0.
Proof.
intros Small Top Result Br Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (v & u & V & Body & ->).
rewrite (frame_load_value _ _ _ _ _ Top Br V) in Body.
set (entry:=set_var (strlit "br") (ValWord br) s) in Body.
destruct (normal_decl _ _ _ _ _ _ Body) as (idx & z & I & Updates & ->).
assert (TopE:has_word entry top_key root).
{ unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
destruct Chain as (nz & low & up & [bound [kind cursor]] & rest).
pose proof (frame_load_value entry root 32 _ _ TopE cursor I) as ->.
set (start:=set_var (strlit "i") (ValWord(n2w slot)) entry) in Updates.
assert (Ready:has_word start top_key root /\ has_word start (strlit "i") (n2w slot) /\
has_word start (strlit "br") br /\ has_word start (strlit "result") rv).
{ unfold start,entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ready as (T & Id & B & R).
destruct (branch_updates_advance start z br root rv lo hi slot fs free Small T Id B R Room Cap
(conj nz (conj low (conj up (conj (conj bound (conj kind cursor)) rest)))) Updates)
as (FinalTop & Slot & Mode & G & C & Smaller).
repeat first [assumption|split|apply leave_word;[discriminate|]].
Qed.
End Qz9a.

Module Qz9b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5c Qz5e Qz61 Qz1 Qz46 Qz4c Qz4d Qz1b Qz60.
Open Scope N_scope.

Import Qz3a.
Import Qz98.

Import Qz99 Qz89 Qz9a Qz43 Qz5 Qz7f.
Import panProps.
Definition branch_value_key:=strlit "bv".
Definition occupancy_key:=strlit "occ".
Definition branch_node_key:=strlit "br".

(** Operations performed before finishing the last child of a branch may
    update its value pointer and length, and the local occupancy counter. *)
Record branch_value_effect {F} (s t:state 64 F) (node:word 64) : Prop := {
value_locals:forall k,k<>occupancy_key -> FLOOKUP(locals t) k=FLOOKUP(locals s) k;
value_globals:globals t=globals s;
value_memory:forall x,w2n node+176<=w2n x -> memory t x=memory s x
}.
Lemma value_effect_refl {F} (s:state 64 F) node : branch_value_effect s s node.
Proof. constructor;auto. Qed.
Lemma value_effect_trans {F} (s u t:state 64 F) node :
branch_value_effect s u node -> branch_value_effect u t node -> branch_value_effect s t node.
Proof. intros [L G M] [L' G' M'];constructor;intros;congruence || (rewrite L',L by assumption;reflexivity) ||
(rewrite M',M by assumption;reflexivity). Qed.

Definition bv_bindings {F} (s:state 64 F) node ptr len tag total :=
has_word s branch_node_key node /\ FLOOKUP(locals s) branch_value_key=Some(panSem.RStruct
[tag;ValWord ptr;ValWord len;total]).
Lemma value_bindings_preserved {F} (s t:state 64 F) node ptr len tag total :
branch_value_effect s t node -> bv_bindings s node ptr len tag total -> bv_bindings t node ptr len tag total.
Proof.
intros [L G M] [B V];split;unfold has_word;rewrite L by discriminate;assumption.
Qed.

Inductive value_prefix : prog 64 -> Prop :=
| value_prefix_skip : value_prefix panLang.Skip
| value_prefix_assign e : value_prefix (Assign Local occupancy_key e)
| value_prefix_store offset field : offset<176 -> (field=1 \/ field=2) ->
value_prefix (Store (increment branch_node_key (n2w offset)) (RField field (Var Local branch_value_key)))
| value_prefix_seq a b : value_prefix a -> value_prefix b -> value_prefix (Seq a b)
| value_prefix_if g a b : value_prefix a -> value_prefix b -> value_prefix (If g a b).

Lemma value_prefix_sound {F} p (shape:value_prefix p) : forall (s t:state 64 F) node ptr len tag total,
w2n node+176<=dimword 64 -> bv_bindings s node ptr len tag total ->
evaluate(p,s)=(None,t) -> branch_value_effect s t node.
Proof.
induction shape;intros s t node ptr len tag total fit bind E.
- rewrite evaluate_eqn in E;injection E as <-;apply value_effect_refl.
- destruct (assignment_state _ _ _ _ E) as (v & _ & ->);constructor;try reflexivity.
intros k diff;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct bind as (B & V).
assert (W:exists w,eval s (RField field (Var Local branch_value_key))=Some(ValWord w)).
{ destruct H0 as [->| ->];cbn [eval];rewrite V;[exists ptr|exists len];reflexivity. }
destruct W as [w W];destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ B) W E) as (_ & _ & Same).
destruct (store_keeps_bindings _ _ _ _ E) as (L & G);constructor;[now rewrite L|exact G|].
intros x X;apply Same;intros ->;rewrite frame_slot_offset in X by lia;lia.
- destruct (seq_done _ _ _ _ E) as (u & A & B);pose proof (IHshape1 s u _ _ _ _ _ fit bind A) as first.
eapply value_effect_trans;[exact first|eapply IHshape2;[exact fit|eapply value_bindings_preserved;[exact first|exact bind]|exact B]].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s g) as [[[v]| | ]|];try discriminate E.
destruct (negb _);[eapply IHshape1|eapply IHshape2];eassumption.
Qed.

Definition last_value_updates := match advance_branch with
| Seq _ (If _ _ (Dec _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq p _)))))=>p
| _=>panLang.Skip end.
Lemma guest_last_value_updates : value_prefix last_value_updates.
Proof.
unfold last_value_updates,advance_branch;cbv [witness_loop snd Qz3.function_body Ast.guestFn__decode_witness_node_body body].
apply value_prefix_if;[apply value_prefix_seq;[apply (value_prefix_store 160 1)|apply value_prefix_seq;
[apply (value_prefix_store 168 2)|apply value_prefix_if]]|];try apply value_prefix_skip;try apply value_prefix_assign;lia.
Qed.

Lemma mpt_fail_lookup : FLOOKUP guest_table (strlit "mpt_fail")=
Some ([(strlit "code",One)],(Qz3.function_body Ast.guestFn_mpt_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma mpt_fail_guard {F} g args (s t:state 64 F) : code s=guest_table ->
evaluate(If g (Call (Some(None,None)) (strlit "mpt_fail") args) panLang.Skip,s)=(None,t) -> t=s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E.
destruct (negb _);[|rewrite evaluate_eqn in E;now injection E].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|discriminate E];rewrite C in E;unfold lookup_code in E.
rewrite mpt_fail_lookup in E;destruct (_ && _)%bool;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate _) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
exfalso;eapply raise_no_return;exact B.
Qed.

Definition last_branch_tail := match advance_branch with
| Seq _ (If _ _ (Dec _ _ _ (DecCall _ _ _ _ tail)))=>tail | _=>panLang.Skip end.

Theorem finish_last_branch {F} (s t:state 64 F) br root lo hi fs free ptr len tag total :
code s=guest_table -> has_word s top_key root -> has_word s empty_mode (n2w 0) ->
bv_bindings s br ptr len tag total -> w2n br+176<=lo -> hi<=dimword 64 ->
witness_chain (memory s) lo hi root (BranchFrame 15::fs) ->
evaluate(last_branch_tail,s)=(None,t) ->
exists parent,has_word t top_key parent /\ has_word t (strlit "result") br /\
has_word t empty_mode (n2w 0) /\ globals t=globals s /\ witness_chain (memory t) lo hi parent fs /\
decoder_rank free fs 0<decoder_rank free (BranchFrame 15::fs) 0.
Proof.
intros Code Top Mode Bind Room Cap Chain E.
destruct (Qz3c.normal_decl _ _ _ _ _ _ E) as (occ & z & Read & Body & ->).
set (start:=set_var occupancy_key occ s) in *.
destruct (seq_done _ _ _ _ Body) as (u & Update & Rest).
destruct (seq_done _ _ _ _ Rest) as (v & Guard & Save).
assert (Le:lo<=hi) by (destruct Chain as (_ & A & B & _);lia).
assert (Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (B':bv_bindings start br ptr len tag total) by (apply (value_bindings_preserved s start);assumption).
pose proof (value_prefix_sound last_value_updates guest_last_value_updates start u br ptr len tag total ltac:(lia) B' Update) as Effect.
pose proof (value_effect_trans s start u br Tmp Effect) as [L G Other].
assert (CodeU:code u=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof (mpt_fail_guard _ _ u v CodeU Guard) as ->.
assert (Copy:witness_chain (memory u) lo hi root (BranchFrame 15::fs)).
{ apply (witness_chain_protected _ (memory s) _ lo);try assumption;try lia;intros a A;apply Other;lia. }
assert (Key:forall name w,name<>occupancy_key -> has_word s name w -> has_word u name w).
{ intros name w D;unfold has_word;rewrite L by exact D;auto. }
destruct (finish_node_fields_state branch_node_key u z root br lo hi (BranchFrame 15) fs free
ltac:(discriminate) (Key branch_node_key br ltac:(discriminate) (proj1 Bind)) (Key top_key root ltac:(discriminate) Top)
(Key empty_mode (n2w 0) ltac:(discriminate) Mode) ltac:(lia) Cap Copy Save)
as (prev & T & R & M & Gz & Tail & Decrease).
exists prev;rewrite G in Gz.
repeat first [assumption|split|apply Qz3c.leave_word;[discriminate|]].
Qed.
End Qz9b.

Module Qz9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Lemma returned_item_words {F} (args:list (panSem.v 64)) pc ls rt (s t:state 64 F) value :
lookup_code guest_table (strlit "rlp_item") args=Some(pc,(ls,rt)) ->
code s=guest_table -> evaluate(pc,s)=(Some(panSem.Return value),t) ->
exists tag ptr len total:word 64,value=panSem.RStruct [ValWord tag;ValWord ptr;ValWord len;ValWord total].
Proof.
intros L C E. unfold lookup_code in L. rewrite item_lookup in L. destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
pose proof E as B. unfold function_body in B. cbn [guestFn_rlp_item body] in B.
destruct (after_rlp_guard _ _ _ _ _ _ C B) as (Guard & Next).
destruct (returned_decl _ _ _ _ _ _ _ Next) as (byte0 & u & Read & _).
cbn [eval] in Guard,Read.
destruct (FLOOKUP (locals s) (strlit "len")) as [[[len]| | ]|] eqn:L;try discriminate Guard.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[p]| | ]|] eqn:P;try discriminate Read.
destruct (item_slice_body s p len C P L _ _ E) as (h & n & tag & -> & _).
eauto 8.
Qed.

Definition last_slot := match advance_branch with Seq _ (If _ _ p)=>p | _=>panLang.Skip end.
Theorem last_slot_pops {F} (s t:state 64 F) hp fp sp hi br root fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s branch_node_key br -> has_word s top_key root -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(last_slot,s)=(None,t) ->
exists parent,has_word t top_key parent /\ has_word t (strlit "result") br /\
has_word t empty_mode (n2w 0) /\ arena_pointers t hp fp sp /\
witness_chain (memory t) (w2n sp) hi parent fs /\
decoder_rank free fs 0<decoder_rank free (BranchFrame 15::fs) 0.
Proof.
intros M P O Br T Mode Room Bound Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (arr & u & Read & B & ->).
set (start:=set_var (strlit "arr2") arr s) in *.
destruct (normal_bind _ _ _ _ _ _ _ B) as (args & pc & ls & rt & value & z & y & A & L & Run & Rest & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "rlp_item") args=Some(pc,(ls,rt))) in L;rewrite C in L.
set (entry:=set_locals ls (dec_clock start)) in *.
destruct (returned_item_words _ _ _ _ entry z _ L C Run) as (tag & ptr & len & total & ->).
destruct (item_keeps_witness _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run) as ((Ptrs & _ & _) & Frames).
set (after:=set_var branch_value_key (panSem.RStruct [ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals (locals start) z)) in *.
assert (Local:forall key w,key<>branch_value_key -> key<>strlit "arr2" -> has_word s key w -> has_word after key w).
{ intros key w D D' H;unfold after,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence. }
assert (Bind:bv_bindings after br ptr len (ValWord tag) (ValWord total)).
{ split;[exact (Local branch_node_key br ltac:(discriminate) ltac:(discriminate) Br)|unfold after;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert (Cz:code after=guest_table) by (exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C)).
change (evaluate(last_branch_tail,after)=(None,y)) in Rest.
destruct (finish_last_branch after y br root (w2n sp) hi fs free ptr len _ _ Cz
(Local top_key root ltac:(discriminate) ltac:(discriminate) T) (Local empty_mode (n2w 0) ltac:(discriminate) ltac:(discriminate) Mode)
Bind Room Bound Frames Rest) as (parent & Top & Res & Mode' & Globals & Final & Dec).
exists parent;assert (PtrY:arena_pointers y hp fp sp) by (unfold arena_pointers;rewrite Globals;exact Ptrs).
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Top]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Res]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Mode']] |].
split;[exact PtrY|split;assumption].
Qed.
End Qz9c.

Module Qz9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Lemma leaf_search_break {F} : @preserves_data F panLang.Break.
Proof. intros s t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity. Qed.
Ltac lookup_frame_leaf :=
first [apply frame_read;apply (read_only_sound _ no_reads_sound);reflexivity
|apply frame_read;exact leaf_search_break
|apply frame_dec;lookup_frame_leaf|apply frame_seq;lookup_frame_leaf
|apply frame_if;lookup_frame_leaf|apply frame_while;lookup_frame_leaf].
Lemma find_leaf_frame {F} : @frame_call F (strlit "htab_find_leaf").
Proof.
apply (frame_entry _ [(strlit "t",One);(strlit "key",One)] (function_body guestFn_htab_find_leaf) One).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_htab_find_leaf body];lookup_frame_leaf.
Qed.
Lemma memeq_frame {F} : @frame_call F (strlit "memeq").
Proof.
apply (frame_entry _ [(strlit "a",One);(strlit "b",One);(strlit "n",One)] (function_body guestFn_memeq) One).
- vm_compute;reflexivity.
- apply frame_read;apply (read_only_sound _ no_reads_sound);reflexivity.
Qed.
Ltac lookup_frame_calls callee :=
first [lookup_frame_leaf
|apply frame_bind_read;[first [exact callee|exact memeq_frame]|lookup_frame_calls callee]
|apply frame_dec;lookup_frame_calls callee|apply frame_seq;lookup_frame_calls callee
|apply frame_if;lookup_frame_calls callee].
Lemma get_leaf_frame {F} : @frame_call F (strlit "htab_get").
Proof.
apply (frame_entry _ [(strlit "t",One);(strlit "key",One)] (function_body guestFn_htab_get) (Comb [One;One])).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_htab_get body];lookup_frame_calls (@find_leaf_frame F).
Qed.
Theorem database_lookup_frame {F} : @frame_call F (strlit "nodedb_lookup").
Proof.
apply (frame_entry _ [(strlit "db",One);(strlit "hash",One)] (function_body guestFn_nodedb_lookup) (Comb [One;One;One])).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_nodedb_lookup body];lookup_frame_calls (@get_leaf_frame F).
Qed.
End Qz9d.

Module Qz9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Definition popped_branch {F} (t:state 64 F) hp fp sp hi br fs :=
exists parent,has_word t top_key parent /\ has_word t (strlit "result") br /\
has_word t empty_mode (n2w 0) /\ arena_pointers t hp fp sp /\ witness_chain (memory t) (w2n sp) hi parent fs.

Lemma advance_last_cursor {F} (s t:state 64 F) hp fp sp hi br root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(advance_branch,s)=(None,t) -> popped_branch t hp fp sp hi br fs.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Idx) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (start:=set_var (strlit "i") (ValWord(n2w 16)) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word start (strlit "i") (n2w 16)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (15+1) with 16 in Test;fold start in Test;rewrite IU in Test.
change (evaluate(last_slot,start)=(None,t)) in Test.
assert (Words:has_word start top_key root /\ has_word start branch_node_key br /\ has_word start empty_mode (n2w 0)).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as [T [B Md]].
destruct (last_slot_pops start t hp fp sp hi br root fs 0 M P O B T Md Room Cap Chain Test)
as (parent & H & R & Q & Ptr & Ch & _);exists parent;auto 6.
Qed.

Lemma final_branch_updates {F} (s t:state 64 F) hp fp sp hi br root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(branch_updates,s)=(None,t) -> popped_branch t hp fp sp hi br fs.
Proof.
intros M P O Top Idx Br Rv Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Child & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Occupancy & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _
(child_address_eval s br 15 Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as [L G].
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame 15::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a A;apply Other;intros ->;rewrite frame_slot_offset in A by lia;lia. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
destruct (update_occupancy u v root (w2n sp) hi _ _ _ Tu Cap Cu Occupancy) as (Lv & Gv & Cv).
apply (advance_last_cursor v t hp fp sp hi br root fs);try assumption.
{ eapply mapped_preserved;[exact Occupancy|eapply mapped_preserved;[exact Child|exact M]]. }
{ unfold arena_pointers;rewrite Gv,G;exact P. }
all: unfold has_word;rewrite Lv,L;assumption.
Qed.

Lemma final_branch_resume {F} (s t:state 64 F) hp fp sp hi br root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=panSem.Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(resume_branch,s)=(None,t) -> popped_branch t hp fp sp hi br fs.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w 15)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w 15) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).
destruct (final_branch_updates entry v hp fp sp hi br root rv fs M P O T' I Br R Md Room Cap Chain Updates)
as (parent & Top' & Result & Mode' & Ptr & Ch).
exists parent;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Top']]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Result]]|].
split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Mode']]|].
split;assumption.
Qed.

Theorem resume_branch_decreases {F} (s t:state 64 F) hp fp sp hi br root rv slot fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=panSem.Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) ->
exists top frames mode,has_word t top_key top /\ has_word t empty_mode (n2w mode) /\
arena_pointers t hp fp sp /\ witness_chain (memory t) (w2n sp) hi top frames /\
decoder_rank free frames mode<decoder_rank free (BranchFrame slot::fs) 0 /\
((slot<15 /\ has_word t (strlit "slot") (n2w(slot+1)) /\ frames=BranchFrame(slot+1)::fs /\ mode=2) \/
(slot=15 /\ has_word t (strlit "result") br /\ frames=fs /\ mode=0)).
Proof.
intros M P O Top Rv Md Br Room Cap Chain E.
destruct (N.lt_ge_cases slot 15) as [Lt|Last].
- destruct (resume_witness_branch s t br root rv (w2n sp) hi slot fs free Lt Top Rv Br Room Cap Chain E)
as (T & S & Mode & G & Ch & Rank).
exists root,(BranchFrame(slot+1)::fs),2;split;[exact T|split;[exact Mode|split]].
+ unfold arena_pointers;rewrite G;exact P.
+ split;[exact Ch|split;[exact Rank|left;auto 6]].
- assert (Lim:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
assert (slot=15) by lia;subst slot.
destruct (final_branch_resume s t hp fp sp hi br root rv fs M P O Top Rv Md Br Room Cap Chain E)
as (parent & T & Res & Mode & Ptr & Ch).
exists parent,fs,0;split;[exact T|split;[exact Mode|split;[exact Ptr|split;[exact Ch|split]]]].
+ apply decoder_pop.
+ right;auto.
Qed.
End Qz9e.

Module Qz9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import Qz9e Qz36.
Definition resume_nonempty := match snd witness_loop with If _ _ (If _ _ (If _ _ p))=>p|_=>panLang.Skip end.
Definition write_hash := match resume_nonempty with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Lemma enter_resume {F} (s:state 64 F) root :
has_word s empty_mode (n2w 0) -> has_word s top_key root -> root<>n2w 0 ->
evaluate(snd witness_loop,s)=evaluate(resume_nonempty,s).
Proof.
intros M T NZ;cbv [witness_loop snd function_body guestFn__decode_witness_node_body body resume_nonempty].
etransitivity;[apply take_false;rewrite (branch_guard _ _ _ _ M);reflexivity|].
etransitivity;[apply take_false;rewrite (branch_guard _ _ _ _ M);reflexivity|].
apply take_false;rewrite (branch_guard _ _ _ _ T);destruct (bool_decide (root=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity].
Qed.

Lemma hash_store_effect {F} (s t:state 64 F) rv (sp:word 64) :
has_word s (strlit "result") rv -> w2n rv+32<=w2n sp ->
evaluate(write_hash,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ unchanged_above s t (w2n sp).
Proof.
intros R Room E;cbv [write_hash resume_nonempty witness_loop snd function_body guestFn__decode_witness_node_body body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
match type of E with context [eval s ?g]=>destruct (eval s g) as [[[w]| | ]|] eqn:G end;try discriminate E.
destruct (negb _).
- cbn [eval extra.OPT_MMAP] in G;destruct (FLOOKUP (locals s) (strlit "hash")) as [[[h]| | ]|] eqn:H;try discriminate G.
destruct (stored_word s t (increment (strlit "result") (n2w 24)) (Var Local (strlit "hash")) _ h (increment_eval s _ rv (n2w 24) R) H E) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ E) as [L Gl];split;[exact Gl|split;[exact L|]].
intros a Above;apply Other;intros ->;rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|split;[reflexivity|unfold unchanged_above;intros;reflexivity]].
Qed.

Lemma branch_kind_dispatch {F} (s t:state 64 F) root p q :
has_word s top_key root -> memory s (root+n2w 8)%w=Word(n2w 2) ->
evaluate(If (Cmp Equal (panLang.Load One (increment top_key (n2w 8))) (panLang.Const(n2w 1))) p q,s)=(None,t) ->
evaluate(q,s)=(None,t).
Proof.
intros Top Kind E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
rewrite (increment_eval s _ _ (n2w 8) Top) in E;cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec _);[rewrite Kind in E;exact E|discriminate E].
Qed.

Theorem branch_iteration_decreases {F} (s t:state 64 F) hp fp sp hi br root rv slot fs free :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=panSem.Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists top frames mode,has_word t top_key top /\ has_word t empty_mode (n2w mode) /\
arena_pointers t hp fp sp /\ witness_chain (memory t) (w2n sp) hi top frames /\
decoder_rank free frames mode<decoder_rank free (BranchFrame slot::fs) 0 /\
((slot<15 /\ has_word t (strlit "slot") (n2w(slot+1)) /\ frames=BranchFrame(slot+1)::fs /\ mode=2) \/
(slot=15 /\ has_word t (strlit "result") br /\ frames=fs /\ mode=0)).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).
destruct (resume_branch_decreases z u hp fp sp hi br root rv slot fs free
(mapped_preserved _ _ _ _ Update M) Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R)
(Words empty_mode (n2w 0) ltac:(discriminate) Md) ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Run)
as (newtop & frames & mode & T & Mode & P & C & Rank & Next).
exists newtop,frames,mode;split;[apply leave_word;[discriminate|exact T]|split;[apply leave_word;[discriminate|exact Mode]|]].
split;[exact P|split;[exact C|split;[exact Rank|]]].
destruct Next as [(Lt & Slot & Fs & Md2)|(Last & Result & Fs & Md0)].
- left;split;[exact Lt|split;[apply leave_word;[discriminate|exact Slot]|auto]].
- right;split;[exact Last|split;[apply leave_word;[discriminate|exact Result]|auto]].
Qed.
End Qz9f.
